import java.lang.reflect.Array;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.BiFunction;

/**
 * Elements moved by java.lang.reflect.Array (test ClassObjTest).
 */
public class ReflectArrays {

    public static final Set<String> SEEN = new TreeSet<>();

    public static void hit(String name) {
        SEEN.add(name);
    }

    interface Element {
        void run();
    }

    public static void main(String[] args) {
        Object[] got = {new Got()};
        ((Element) Array.get(got, 0)).run();
        Element[] set = new Element[1];
        Array.set(set, 0, new Put());
        set[0].run();
        box(Array.get(new int[1], 0));
        BiFunction<Object, Integer, Object> reference = Array::get;
        indirect(reference);
        Put[] filtered = new Put[1];
        try {
            Array.set(filtered, 0, pick(args));
        } catch (IllegalArgumentException e) {
            hit("refused");
        }
        for (Put p : filtered) {
            if (p != null) {
                ((Element) p).run();
            }
        }
    }

    static Object pick(String[] args) {
        return args.length == 1 ? new Put() : new Never();
    }

    static void box(Object o) {
        ((Comparable<?>) o).hashCode();
        if (((Number) o).intValue() == 0) {
            hit("box");
        }
    }

    static void indirect(BiFunction<Object, Integer, Object> reference) {
        ((Element) reference.apply(new Element[]{new Indirect()}, 0)).run();
    }

    static class Got implements Element {
        public void run() {
            hit("got");
        }
    }

    static class Put implements Element {
        public void run() {
            hit("put");
        }
    }

    static class Never implements Element {
        public void run() {
            hit("never");
        }
    }

    static class Indirect implements Element {
        public void run() {
            hit("indirect");
        }
    }
}
