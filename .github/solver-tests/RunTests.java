import org.junit.platform.engine.TestExecutionResult;
import org.junit.platform.engine.UniqueId;
import org.junit.platform.engine.discovery.ClassNameFilter;
import org.junit.platform.engine.discovery.DiscoverySelectors;
import org.junit.platform.engine.support.descriptor.ClassSource;
import org.junit.platform.launcher.TestExecutionListener;
import org.junit.platform.launcher.TestIdentifier;
import org.junit.platform.launcher.TestPlan;
import org.junit.platform.launcher.core.LauncherDiscoveryRequestBuilder;
import org.junit.platform.launcher.core.LauncherFactory;

import java.io.IOException;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

/**
 * {@code list <folder of test classes> <file>}: writes the name of every class with tests, test suites left out.<br>
 * {@code run <class> <file>}: runs the tests of one class and writes one line per case, {@code <status> <case> <message>}
 * with tabs between, and the line {@code END} after the last one. A file without that line is not a result.
 */
public final class RunTests {

    private RunTests() {
    }

    public static void main(String[] args) throws IOException {
        switch (args[0]) {
            case "list" -> list(Path.of(args[1]), Path.of(args[2]));
            case "run" -> run(args[1], Path.of(args[2]));
            default -> throw new IllegalArgumentException(args[0]);
        }
        System.exit(0); // a test may leave a thread behind
    }

    private static void list(Path classes, Path file) throws IOException {
        TestPlan plan = LauncherFactory.create().discover(LauncherDiscoveryRequestBuilder.request()
                .selectors(DiscoverySelectors.selectClasspathRoots(Set.of(classes)))
                .filters(ClassNameFilter.includeClassNamePatterns(".*"))
                .build());
        Set<String> names = new TreeSet<>();
        for (TestIdentifier root : plan.getRoots()) {
            if (root.getUniqueId().contains("suite")) {
                continue;
            }
            for (TestIdentifier each : plan.getDescendants(root)) {
                each.getSource().filter(ClassSource.class::isInstance).map(ClassSource.class::cast)
                        .map(source -> source.getClassName().replaceFirst("\\$.*", ""))
                        .ifPresent(names::add);
            }
        }
        Files.write(file, names);
    }

    private static void run(String className, Path file) throws IOException {
        if (!RunTests.class.desiredAssertionStatus()) {
            throw new IllegalStateException("assertions are off");
        }
        try (PrintWriter result = new PrintWriter(file.toFile(), StandardCharsets.UTF_8)) {
            LauncherFactory.create().execute(LauncherDiscoveryRequestBuilder.request()
                    .selectors(DiscoverySelectors.selectClass(className))
                    .build(), new TestExecutionListener() {
                @Override
                public void executionStarted(TestIdentifier id) {
                    if (id.isTest()) {
                        write("STARTED", id, "");
                    }
                }

                @Override
                public void executionSkipped(TestIdentifier id, String reason) {
                    write("SKIPPED", id, reason);
                }

                @Override
                public void executionFinished(TestIdentifier id, TestExecutionResult told) {
                    if (id.isTest() || told.getStatus() != TestExecutionResult.Status.SUCCESSFUL) {
                        told.getThrowable().ifPresent(Throwable::printStackTrace);
                        write(told.getStatus().name(), id, told.getThrowable().map(String::valueOf).orElse(""));
                    }
                }

                private synchronized void write(String status, TestIdentifier id, String message) {
                    result.println(status + "\t" + name(id) + "\t" + message.replaceAll("\\s+", " "));
                    result.flush();
                }
            });
            result.println("END");
        }
    }

    /** The methods and the numbers of the repeated or given cases: {@code solves(java.lang.String)#3}. */
    private static String name(TestIdentifier id) {
        String name = UniqueId.parse(id.getUniqueId()).getSegments().stream()
                .filter(segment -> !segment.getType().equals("engine") && !segment.getType().equals("class"))
                .map(UniqueId.Segment::getValue)
                .collect(Collectors.joining());
        return name.isEmpty() ? "class" : name;
    }
}
