import java.util.ArrayList;
import java.util.HashSet;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.function.BiConsumer;
import java.util.function.BinaryOperator;
import java.util.function.Function;
import java.util.function.Supplier;
import java.util.stream.Collector;
import java.util.stream.Collectors;
import java.util.stream.Stream;

/**
 * Each sink is handed what one call of collect gives.
 */
class Collects {

    static final Set<String> SEEN = new HashSet<>();

    public static void main(String[] args) {
        List<Object> values = new ArrayList<>();
        values.add("a");
        values.add("b");
        sinkList(values.stream().collect(Collectors.toList()));
        sinkSet(values.stream().filter(v -> v != null).collect(Collectors.toSet()));
        sinkMap(values.stream().collect(Collectors.toMap(v -> v, v -> v)));
        sinkLinked(values.stream().collect(Collectors.toCollection(LinkedList::new)));
        sinkTree(values.stream().collect(Collectors.toCollection(TreeSet::new)));
        sinkGrouped(values.stream().collect(Collectors.groupingBy(v -> v)));
        Map<Object, Set<Object>> inner = values.stream().collect(
                Collectors.groupingBy(v -> v, TreeMap::new, Collectors.toSet()));
        sinkTreeMap(inner);
        sinkInner(inner.values().iterator().next());
        sinkOwn(values.stream().collect(Collector.of(Box::new, Box::put, Box::join)));
        sinkFinished(values.stream().collect(
                Collector.of(Box::new, Box::put, Box::join, Lid::new)));
        sinkThree(values.stream().collect(Box::new, Box::put, Box::join));
        sinkParallel(values.parallelStream().collect(Collectors.toCollection(LinkedList::new)));
        sinkConcurrent(values.parallelStream().unordered()
                .collect(Collectors.groupingByConcurrent(v -> v)));
        sinkOnce(values.stream().collect(Gather.once()));
        sinkHelper(all(values.stream(), Collectors.toCollection(LinkedList::new)));
        sinkHelper(all(values.stream(), Collectors.toCollection(TreeSet::new)));
        sinkClass(values.stream().collect(new Mine()));
        sinkThen(values.stream().collect(
                Collectors.collectingAndThen(Collectors.toList(), Lid::new)));
        Pair both = values.stream().collect(Collectors.teeing(
                Collectors.toList(), Collectors.toSet(), Pair::new));
        sinkTee(both);
        sinkTeeFirst(both.first());
        sinkLibrary(Gather.inside(values));
        Function<Collector<Object, ?, LinkedList<Object>>, LinkedList<Object>> named =
                values.stream()::collect;
        sinkNamed(named.apply(Collectors.toCollection(LinkedList::new)));
        sinkPartition(values.stream().collect(Collectors.partitioningBy(v -> v != null)).get(true));
    }

    private static <R> R all(Stream<Object> values, Collector<Object, ?, R> collector) {
        return values.collect(collector);
    }

    private static void seen(String sink, Object value) {
        SEEN.add(sink + " " + value.getClass().getName());
    }

    static void sinkList(Object o) { seen("sinkList", o); }

    static void sinkSet(Object o) { seen("sinkSet", o); }

    static void sinkMap(Object o) { seen("sinkMap", o); }

    static void sinkLinked(Object o) { seen("sinkLinked", o); }

    static void sinkTree(Object o) { seen("sinkTree", o); }

    static void sinkGrouped(Object o) { seen("sinkGrouped", o); }

    static void sinkTreeMap(Object o) { seen("sinkTreeMap", o); }

    static void sinkInner(Object o) { seen("sinkInner", o); }

    static void sinkOwn(Object o) { seen("sinkOwn", o); }

    static void sinkFinished(Object o) { seen("sinkFinished", o); }

    static void sinkThree(Object o) { seen("sinkThree", o); }

    static void sinkParallel(Object o) { seen("sinkParallel", o); }

    static void sinkConcurrent(Object o) { seen("sinkConcurrent", o); }

    static void sinkOnce(Object o) { seen("sinkOnce", o); }

    static void sinkHelper(Object o) { seen("sinkHelper", o); }

    static void sinkClass(Object o) { seen("sinkClass", o); }

    static void sinkThen(Object o) { seen("sinkThen", o); }

    static void sinkTee(Object o) { seen("sinkTee", o); }

    static void sinkTeeFirst(Object o) { seen("sinkTeeFirst", o); }

    static void sinkLibrary(Object o) { seen("sinkLibrary", o); }

    static void sinkNamed(Object o) { seen("sinkNamed", o); }

    static void sinkPartition(Object o) { seen("sinkPartition", o); }

    static class Box {

        Object held;

        void put(Object value) {
            held = value;
        }

        Box join(Box other) {
            return held == null ? other : this;
        }
    }

    record Lid(Object of) { }

    record Pair(Object first, Object second) { }

    /**
     * A collector of a class of the program.
     */
    static class Mine implements Collector<Object, Box, Box> {

        @Override
        public Supplier<Box> supplier() {
            return Box::new;
        }

        @Override
        public BiConsumer<Box, Object> accumulator() {
            return Box::put;
        }

        @Override
        public BinaryOperator<Box> combiner() {
            return Box::join;
        }

        @Override
        public Function<Box, Box> finisher() {
            return box -> box;
        }

        @Override
        public Set<Characteristics> characteristics() {
            return Set.of();
        }
    }
}
