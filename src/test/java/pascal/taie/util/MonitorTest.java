/*
 * Tai-e: A Static Analysis Framework for Java
 *
 * Copyright (C) 2022 Tian Tan <tiantan@nju.edu.cn>
 * Copyright (C) 2022 Yue Li <yueli@nju.edu.cn>
 *
 * This file is part of Tai-e.
 *
 * Tai-e is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * Tai-e is distributed in the hope that it will be useful,but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
 * or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General
 * Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.util;

import org.junit.jupiter.api.Test;

import java.io.IOException;
import java.io.InputStream;
import java.lang.management.MemoryMXBean;
import java.lang.management.MemoryUsage;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.Proxy;
import java.nio.charset.StandardCharsets;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.locks.LockSupport;
import java.util.function.BooleanSupplier;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assertions.assertThrows;

public class MonitorTest {

    private static final long MB = 1024L * 1024L;

    private static final long NON_HEAP_MB = 3;

    /**
     * Process CPU sampling kills Temurin 17 test JVMs natively
     * (getProcessCpuLoad0 in management_ext.dll), so the class must not
     * reference the com.sun.management bean or its CPU getter.
     */
    @Test
    void classFileDoesNotReferenceProcessCpuSampling() throws IOException {
        String classFile;
        try (InputStream in = Monitor.class.getResourceAsStream("Monitor.class")) {
            assertNotNull(in, "Monitor.class not found");
            classFile = new String(in.readAllBytes(), StandardCharsets.ISO_8859_1);
        }
        assertFalse(classFile.contains("com/sun/management"));
        assertFalse(classFile.contains("getProcessCpuLoad"));
        assertFalse(classFile.contains("getOperatingSystemMXBean"));
    }

    @Test
    void outputKeepsElapsedTimeAndMemoryAndHasNoCpuText() {
        Monitor monitor = new Monitor("MonitorTest.output");
        monitor.start();
        waitAtLeast(50);
        monitor.stop();

        assertTrue(monitor.inSecond() >= 0.04F, "elapsed time must be measured");
        String text = monitor.toString();
        assertTrue(text.matches("\\[MonitorTest\\.output] elapsed time: \\d+[.,]\\d\\ds"
                + "; Memory usage: start \\d+MB, peak \\d+MB, end \\d+MB"), text);
        assertFalse(text.contains("CPU"));
    }

    @Test
    void lineIsTheOldLineWithoutTheCpuPart() throws Exception {
        Monitor monitor = new Monitor("MonitorTest.identity");
        monitor.start();
        waitAtLeast(20);
        monitor.stop();

        String old = oldText("MonitorTest.identity", monitor.inSecond(), 0, 0, 0,
                readLong(monitor, "startMemoryMB"),
                readLong(monitor, "peakMemoryMB"),
                readLong(monitor, "endMemoryMB"));
        String cpuPart = String.format(
                "; CPU usage: start %.2f%%, peak %.2f%%, end %.2f%%", 0.0, 0.0, 0.0);
        assertTrue(old.contains(cpuPart));
        // Equal as a whole, so the memory part is byte for byte the old one.
        assertEquals(old.replace(cpuPart, ""), monitor.toString());
    }

    @Test
    void memoryIsHeapPlusNonHeap() throws Exception {
        Monitor monitor = monitorWithHeapSamples("MonitorTest.sum", 10, 10);
        monitor.start();
        monitor.stop();

        long total = 10 + NON_HEAP_MB;
        assertEquals(expectedMemoryPart(total, total, total), memoryPart(monitor));
    }

    @Test
    void peakCoversTheStartSample() throws Exception {
        Monitor monitor = monitorWithHeapSamples("MonitorTest.peakStart", 10, 5);
        monitor.start();
        monitor.stop();

        assertEquals(expectedMemoryPart(10 + NON_HEAP_MB, 10 + NON_HEAP_MB, 5 + NON_HEAP_MB),
                memoryPart(monitor));
    }

    @Test
    void peakCoversTheEndSample() throws Exception {
        Monitor monitor = monitorWithHeapSamples("MonitorTest.peakEnd", 5, 10);
        monitor.start();
        monitor.stop();

        assertEquals(expectedMemoryPart(5 + NON_HEAP_MB, 10 + NON_HEAP_MB, 10 + NON_HEAP_MB),
                memoryPart(monitor));
    }

    @Test
    void peakIsUpdatedAtStartBeforeAnyPeriodicSample() throws Exception {
        Monitor monitor = monitorWithHeapSamples("MonitorTest.peakAtStart", 7, 7);
        monitor.start();
        try {
            assertEquals(7L + NON_HEAP_MB, readLong(monitor, "peakMemoryMB"));
        } finally {
            monitor.stop();
        }
    }

    @Test
    void periodicSampleKeepsTheHighestValue() throws Exception {
        Monitor monitor = monitorWithHeapSamples("MonitorTest.periodic", 5, 20, 2);
        Method sample = Monitor.class.getDeclaredMethod("updatePeakValues");
        sample.setAccessible(true);

        sample.invoke(monitor);
        assertEquals(5L + NON_HEAP_MB, readLong(monitor, "peakMemoryMB"));
        sample.invoke(monitor);
        assertEquals(20L + NON_HEAP_MB, readLong(monitor, "peakMemoryMB"));
        sample.invoke(monitor);
        assertEquals(20L + NON_HEAP_MB, readLong(monitor, "peakMemoryMB"));
    }

    @Test
    void elapsedTimeIsCountedAndPrinted() throws Exception {
        Monitor monitor = monitorWithHeapSamples("MonitorTest.elapsed", 1, 1);
        monitor.start();
        waitAtLeast(100);
        monitor.stop();
        float first = monitor.inSecond();
        assertTrue(first >= 0.025F, "elapsed time must be counted");

        assertTrue(monitor.toString().contains(
                String.format("elapsed time: %.2fs", first)));
    }

    /**
     * The text generator of Monitor before the CPU part was removed.
     */
    private static String oldText(String name, float seconds, double startCpuUsage,
                                  double peakCpuUsage, double endCpuUsage,
                                  long startMemoryMB, long peakMemoryMB, long endMemoryMB) {
        StringBuilder sb = new StringBuilder();
        sb.append(String.format("[%s] elapsed time: %.2fs", name, seconds));
        sb.append(String.format("; CPU usage: start %.2f%%, peak %.2f%%, end %.2f%%",
                startCpuUsage * 100, peakCpuUsage * 100, endCpuUsage * 100));
        sb.append(String.format("; Memory usage: start %dMB, peak %dMB, end %dMB",
                startMemoryMB, peakMemoryMB, endMemoryMB));
        return sb.toString();
    }

    private static String memoryPart(Monitor monitor) {
        String text = monitor.toString();
        String marker = "; Memory usage: ";
        return text.substring(text.indexOf(marker) + marker.length());
    }

    private static long readLong(Monitor monitor, String field) throws Exception {
        Field f = Monitor.class.getDeclaredField(field);
        f.setAccessible(true);
        return f.getLong(monitor);
    }

    /**
     * Returns a monitor whose memory bean reports the given heap sizes (in MB),
     * one per sample and the last one for every later sample, and a constant
     * non-heap size of {@value #NON_HEAP_MB} MB.
     */
    private static Monitor monitorWithHeapSamples(String name, long... heapMB)
            throws Exception {
        int[] calls = {0};
        MemoryMXBean fake = (MemoryMXBean) Proxy.newProxyInstance(
                MonitorTest.class.getClassLoader(),
                new Class<?>[]{MemoryMXBean.class},
                (proxy, method, args) -> switch (method.getName()) {
                    case "getHeapMemoryUsage" -> {
                        long mb = heapMB[Math.min(calls[0]++, heapMB.length - 1)];
                        yield new MemoryUsage(0, mb * MB, mb * MB, -1);
                    }
                    case "getNonHeapMemoryUsage" ->
                            new MemoryUsage(0, NON_HEAP_MB * MB, NON_HEAP_MB * MB, -1);
                    default -> throw new UnsupportedOperationException(method.getName());
                });
        Monitor monitor = new Monitor(name);
        Field bean = Monitor.class.getDeclaredField("memoryBean");
        // Writing a final instance field by reflection may be refused from JDK 26 on.
        bean.setAccessible(true);
        bean.set(monitor, fake);
        return monitor;
    }

    private static String expectedMemoryPart(long startMB, long peakMB, long endMB) {
        return String.format("start %dMB, peak %dMB, end %dMB", startMB, peakMB, endMB);
    }

    private static void waitAtLeast(long millis) {
        long deadline = System.nanoTime() + TimeUnit.MILLISECONDS.toNanos(millis);
        long remaining;
        while ((remaining = deadline - System.nanoTime()) > 0) {
            LockSupport.parkNanos(remaining);
        }
    }

    @Test
    void runAndCountStopsMonitorWhenTaskThrows() {
        String taskName = "MonitorTest.runAndCountStopsMonitorWhenTaskThrows";
        IllegalStateException exception = new IllegalStateException();

        IllegalStateException thrown = assertThrows(IllegalStateException.class, () ->
                Monitor.runAndCount(() -> {
                    // Ensure the sampler thread exists before failing the task.
                    assertTrue(waitUntilMonitorThreadStarts(taskName));
                    throw exception;
                }, taskName));

        assertSame(exception, thrown);
        assertTrue(waitUntilMonitorThreadStops(taskName),
                "Monitor should stop its sampler thread when the task throws");
    }

    @Test
    void runWithTimeoutThrowsWhenTaskTimesOut() {
        RuntimeException exception = assertThrows(RuntimeException.class, () ->
                Monitor.runWithTimeout(taskThatTimesOut(), 0));

        assertTrue(exception.getMessage().contains("timed out"));
    }

    private static Runnable taskThatTimesOut() {
        return () -> LockSupport.parkNanos(TimeUnit.SECONDS.toNanos(10));
    }

    private static boolean waitUntilMonitorThreadStarts(String taskName) {
        return waitUntil(() -> monitorThreads(taskName).anyMatch(Thread::isAlive));
    }

    private static boolean waitUntilMonitorThreadStops(String taskName) {
        return waitUntil(() -> monitorThreads(taskName).noneMatch(Thread::isAlive));
    }

    private static boolean waitUntil(BooleanSupplier condition) {
        long deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(2);
        while (System.nanoTime() < deadline) {
            if (condition.getAsBoolean()) {
                return true;
            }
            sleep();
        }
        return false;
    }

    private static Stream<Thread> monitorThreads(String taskName) {
        String threadName = Monitor.class.getName() + "[" + taskName + "]";
        return Thread.getAllStackTraces()
                .keySet()
                .stream()
                .filter(thread -> thread.getName().equals(threadName));
    }

    private static void sleep() {
        try {
            Thread.sleep(10);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new AssertionError(e);
        }
    }
}
