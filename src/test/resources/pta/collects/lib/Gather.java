import java.util.List;
import java.util.stream.Collector;
import java.util.stream.Collectors;

/**
 * A library that collects, and one that gives a collector made once for all.
 */
public class Gather {

    private static final Collector<Object, ?, Shelf> ONCE =
            Collector.of(Shelf::new, Shelf::put, Shelf::join);

    public static Object inside(List<Object> values) {
        return values.stream().collect(Collectors.toList());
    }

    public static Collector<Object, ?, Shelf> once() {
        return ONCE;
    }

    public static class Shelf {

        private Object held;

        void put(Object value) {
            held = value;
        }

        Shelf join(Shelf other) {
            return held == null ? other : this;
        }
    }
}
