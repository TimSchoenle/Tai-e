import java.io.Serializable;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.lang.ref.WeakReference;
import java.lang.reflect.Array;
import java.util.HashMap;
import java.util.Map;
import java.util.Objects;
import java.util.TreeMap;
import java.util.WeakHashMap;
import java.util.function.Function;

/**
 * The library half of GetClassDoubts: calls whose name says that they only
 * compare or name the class they are given, and what they really do with it.
 */
public class DoubtLib {

    static Object make(Object type) {
        return Array.newInstance(((Class<?>) type).getComponentType(), 1);
    }

    /** An equals that makes an object of the class it is given. */
    static class Taker {
        Object made;

        @Override
        public boolean equals(Object o) {
            made = make(o);
            return false;
        }

        @Override
        public int hashCode() {
            return 1;
        }
    }

    public static Object byEquals(Object array) {
        Taker taker = new Taker();
        ((Object) taker).equals(array.getClass());
        return taker.made;
    }

    /** As byEquals, through a method of the platform. */
    public static Object byObjectsEquals(Object array) {
        Taker taker = new Taker();
        Objects.equals(taker, array.getClass());
        return taker.made;
    }

    static class MakingMap extends HashMap<Object, Object> {
        @Override
        public Object get(Object key) {
            return make(key);
        }
    }

    public static Object byOwnMap(Object array) {
        Map<Object, Object> map = new MakingMap();
        return map.get(array.getClass());
    }

    /** The comparator of a map of the platform makes the object. */
    public static Object byComparator(Object array) {
        Object[] made = {null};
        Map<Object, Object> map = new TreeMap<>((a, b) -> {
            if (a instanceof Class<?>) {
                made[0] = make(a);
            }
            return 0;
        });
        map.put("a", "b");
        map.containsKey(array.getClass());
        return made[0];
    }

    public static Object byLambda(Object array) {
        Function<Object, Object> maker = type -> make(type);
        return maker.apply(array.getClass());
    }

    public static Object byReference(Object array) {
        Function<Object, Class<?>> classOf = Object::getClass;
        return make(classOf.apply(array));
    }

    /** A native method reads the private field of the reference. */
    public static Object byWeakReference(Object array) {
        return make(new WeakReference<Object>(array.getClass()).get());
    }

    public static Object byWeakKey(Object array) {
        Map<Object, Object> map = new WeakHashMap<>();
        map.put(array.getClass(), "a");
        return make(map.keySet().iterator().next());
    }

    /** The private field is read by a handle. */
    static class Handled {
        private static final VarHandle HELD;

        static {
            try {
                HELD = MethodHandles.lookup().findVarHandle(Handled.class, "held", Class.class);
            } catch (ReflectiveOperationException e) {
                throw new ExceptionInInitializerError(e);
            }
        }

        private Class<?> held;

        Handled(Object o) {
            held = o.getClass();
        }

        Object make() {
            return DoubtLib.make((Class<?>) HELD.get(this));
        }
    }

    public static Object byHandle(Object array) {
        return new Handled(array).make();
    }

    /** The private field is written out with the object. */
    static class Stored implements Serializable {
        private final Class<?> stored;

        Stored(Object o) {
            stored = o.getClass();
        }
    }

    public static Object store(Object array) {
        return new Stored(array);
    }

    // ---------- only tests ----------

    public static boolean isKnown(Object array) {
        Map<Object, Object> known = new HashMap<>();
        known.put("a", "b");
        return known.containsKey(array.getClass());
    }

    public static String text(Object array) {
        return String.valueOf(array.getClass()) + new StringBuilder().append(array.getClass());
    }

    public static boolean isSame(Object a, Object b) {
        return Objects.equals(a.getClass(), b.getClass());
    }

    public static String name(Object array) {
        return array.getClass().getName();
    }
}
