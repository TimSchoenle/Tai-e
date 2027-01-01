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

package pascal.taie.analysis.pta.core.solver;

import org.jspecify.annotations.Nullable;

import java.io.EOFException;
import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.List;

/**
 * The {@link FlowStore} on disk (option {@code pfg-plugin-flows-on-disk}):
 * the heap holds one block of pairs per range of sources while they are
 * added, and 4 bytes a pointer once they are grouped.
 * <p>
 * The added pairs go to a file in blocks, each block of one range of
 * sources. The first question reads the ranges one after the other and
 * writes their pairs, grouped by source, to a second file, which answers all
 * questions; the first file goes. Both files are gone when they are closed,
 * also by the end of the process.
 */
final class FlowFile implements FlowStore {

    /**
     * Bytes of an added pair: source, target and tag.
     */
    private static final int ADDED = 3 * Integer.BYTES;

    /**
     * Bytes of a grouped pair: target and tag.
     */
    private static final int GROUPED = 2 * Integer.BYTES;

    /**
     * Most pairs of one source read at once.
     */
    private static final int READ_PAIRS = 1 << 12;

    private final Path directory;

    /**
     * The sources of a range differ in this many low bits.
     */
    private final int rangeBits;

    private final int blockPairs;

    /**
     * Most pairs grouped at once, unless one source has more.
     */
    private final int groupPairs;

    /**
     * By source range, null for one without a pair; null once the pairs are
     * grouped.
     */
    private @Nullable List<@Nullable Range> ranges = new ArrayList<>();

    /**
     * The file of the added pairs, then that of the grouped ones.
     */
    private FileChannel file;

    /**
     * Where the next block of added pairs goes.
     */
    private long end;

    private int size;

    private int largestSource = -1;

    /**
     * Per source the place of its first grouped pair.
     */
    private int[] starts = {};

    /**
     * The pairs of the sources of one range, in the order they were added.
     */
    private static final class Range {

        /**
         * Where the full blocks stand in the file.
         */
        private final List<Long> blocks = new ArrayList<>();

        /**
         * The pairs after those of the full blocks.
         */
        private final ByteBuffer last;

        private Range(int blockPairs) {
            last = ByteBuffer.allocate(blockPairs * ADDED);
        }
    }

    private interface AddedConsumer {
        void accept(int source, int target, int tag);
    }

    /**
     * @param directory where the files stand; made if it is not there
     */
    FlowFile(Path directory) {
        this(directory, 18, 1 << 14, 1 << 23);
    }

    FlowFile(Path directory, int rangeBits, int blockPairs, int groupPairs) {
        this.directory = directory;
        this.rangeBits = rangeBits;
        this.blockPairs = blockPairs;
        this.groupPairs = groupPairs;
        try {
            Files.createDirectories(directory);
            this.file = newFile();
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    private FileChannel newFile() throws IOException {
        return FileChannel.open(Files.createTempFile(directory, "flows-", ".tmp"),
                StandardOpenOption.READ, StandardOpenOption.WRITE,
                StandardOpenOption.DELETE_ON_CLOSE);
    }

    @Override
    public void add(int source, int target, int tag) {
        if (ranges == null) {
            throw new IllegalStateException("a flow after the end of the solve");
        }
        int number = source >>> rangeBits;
        while (ranges.size() <= number) {
            ranges.add(null);
        }
        Range range = ranges.get(number);
        if (range == null) {
            range = new Range(blockPairs);
            ranges.set(number, range);
        }
        range.last.putInt(source).putInt(target).putInt(tag);
        if (!range.last.hasRemaining()) {
            range.blocks.add(end);
            try {
                end = write(range.last.flip(), end);
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
            range.last.clear();
        }
        largestSource = Math.max(largestSource, source);
        size = Math.addExact(size, 1);
    }

    @Override
    public int size() {
        return size;
    }

    @Override
    public void forEach(int source, PairConsumer action) {
        try {
            if (ranges != null) {
                // a grouping that fails leaves the added pairs as they are
                group(ranges);
                ranges = null;
            }
            if (source + 1 >= starts.length) {
                return;
            }
            int to = starts[source + 1];
            for (int from = starts[source]; from < to; from += READ_PAIRS) {
                ByteBuffer pairs = ByteBuffer.allocate(Math.min(to - from, READ_PAIRS) * GROUPED);
                read(pairs, (long) from * GROUPED);
                while (pairs.hasRemaining()) {
                    int target = pairs.getInt();
                    action.accept(target, pairs.getInt());
                }
            }
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    private void group(List<@Nullable Range> added) throws IOException {
        // starts[s + 1] counts the pairs of s, then holds the start of s + 1
        int[] places = new int[largestSource + 2];
        for (Range range : added) {
            if (range != null) {
                forEachAdded(range, (source, target, tag) -> places[source + 1]++);
            }
        }
        for (int at = 1; at < places.length; at++) {
            places[at] += places[at - 1];
        }
        FileChannel log = file;
        FileChannel grouped = newFile();
        try {
            for (int number = 0; number < added.size(); number++) {
                Range range = added.get(number);
                if (range == null) {
                    continue;
                }
                long after = Math.min((long) (number + 1) << rangeBits, largestSource + 1L);
                int from = number << rangeBits;
                while (from < after) {
                    int to = from + 1;
                    while (to < after && places[to + 1] - places[from] <= groupPairs) {
                        to++;
                    }
                    groupSources(range, from, to, places, grouped);
                    from = to;
                }
            }
        } catch (IOException | RuntimeException e) {
            grouped.close();
            throw e;
        }
        file = grouped;
        log.close();
        starts = places;
    }

    /**
     * Writes the pairs of the sources in {@code [from, to)} of the range.
     */
    private void groupSources(Range range, int from, int to, int[] places,
                              FileChannel grouped) throws IOException {
        int first = places[from];
        int count = places[to] - first;
        if (count == 0) {
            return;
        }
        long[] pairs = new long[count];
        int[] next = new int[to - from];
        for (int source = from; source < to; source++) {
            next[source - from] = places[source] - first;
        }
        forEachAdded(range, (source, target, tag) -> {
            if (source >= from && source < to) {
                pairs[next[source - from]++] = (long) target << Integer.SIZE | tag & 0xFFFFFFFFL;
            }
        });
        ByteBuffer block = ByteBuffer.allocate(blockPairs * GROUPED);
        long at = (long) first * GROUPED;
        for (long pair : pairs) {
            block.putLong(pair);
            if (!block.hasRemaining()) {
                at = write(grouped, block.flip(), at);
                block.clear();
            }
        }
        write(grouped, block.flip(), at);
    }

    private void forEachAdded(Range range, AddedConsumer action) throws IOException {
        ByteBuffer block = ByteBuffer.allocate(blockPairs * ADDED);
        for (long place : range.blocks) {
            read(block.clear(), place);
            forEachIn(block, action);
        }
        forEachIn(range.last.duplicate().flip(), action);
    }

    private static void forEachIn(ByteBuffer pairs, AddedConsumer action) {
        while (pairs.hasRemaining()) {
            int source = pairs.getInt();
            int target = pairs.getInt();
            action.accept(source, target, pairs.getInt());
        }
    }

    private long write(ByteBuffer bytes, long at) throws IOException {
        return write(file, bytes, at);
    }

    /**
     * @return the place after the bytes written.
     */
    private static long write(FileChannel to, ByteBuffer bytes, long at) throws IOException {
        long place = at;
        while (bytes.hasRemaining()) {
            place += to.write(bytes, place);
        }
        return place;
    }

    /**
     * Fills the buffer and makes it ready to be read.
     *
     * @throws EOFException if the file is shorter
     */
    private void read(ByteBuffer bytes, long at) throws IOException {
        long place = at;
        while (bytes.hasRemaining()) {
            int count = file.read(bytes, place);
            if (count < 0) {
                throw new EOFException("the file of the flows ends at " + place);
            }
            place += count;
        }
        bytes.flip();
    }

    @Override
    public void close() {
        try {
            file.close();
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }
}
