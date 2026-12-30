import java.lang.reflect.Array;
import java.lang.reflect.Field;
import java.security.Permission;
import java.security.Permissions;
import java.util.HashSet;
import java.util.Set;
import java.util.concurrent.ForkJoinPool;

/**
 * Fixture of GetClassUsesTest: classes that seem to be only compared, named
 * or looked up, and plain objects whose class code of the platform asks for.
 * Each method of one parameter is given the object of one use and checks its
 * class in a real run.
 */
public class GetClassDoubts {

    static final Set<String> SEEN = new HashSet<>();

    static class Equals {
    }

    static class ObjectsEquals {
    }

    static class OwnMap {
    }

    static class Comparator {
    }

    static class Lambda {
    }

    static class Reference {
    }

    static class Handle {
    }

    static class Weak {
    }

    static class WeakKey {
    }

    static class Boxed {
    }

    static class Tested {
    }

    /** Kept under its class by java.security.Permissions. */
    static class OwnPermission extends Permission {
        OwnPermission() {
            super("own");
        }

        @Override
        public boolean implies(Permission permission) {
            return permission == this;
        }

        @Override
        public boolean equals(Object o) {
            return o == this;
        }

        @Override
        public int hashCode() {
            return 1;
        }

        @Override
        public String getActions() {
            return "";
        }
    }

    /** Made again by java.util.concurrent for the thread that waits. */
    public static class Thrown extends RuntimeException {
        public Thrown() {
        }

        public Thrown(Throwable cause) {
            super(cause);
            copied(this);
        }
    }

    static void byEquals(Object o) {
        check(o, "[LGetClassDoubts$Equals;");
    }

    static void byObjectsEquals(Object o) {
        check(o, "[LGetClassDoubts$ObjectsEquals;");
    }

    static void byOwnMap(Object o) {
        check(o, "[LGetClassDoubts$OwnMap;");
    }

    static void byComparator(Object o) {
        check(o, "[LGetClassDoubts$Comparator;");
    }

    static void byLambda(Object o) {
        check(o, "[LGetClassDoubts$Lambda;");
    }

    static void byReference(Object o) {
        check(o, "[LGetClassDoubts$Reference;");
    }

    static void byHandle(Object o) {
        check(o, "[LGetClassDoubts$Handle;");
    }

    static void byWeakReference(Object o) {
        check(o, "[LGetClassDoubts$Weak;");
    }

    static void byWeakKey(Object o) {
        check(o, "[LGetClassDoubts$WeakKey;");
    }

    static void byReflection(Object o) {
        check(o, "[LGetClassDoubts$Boxed;");
    }

    static void copied(Object o) {
        check(o, "GetClassDoubts$Thrown");
    }

    static void named(Object o) {
        check(o, "java.lang.String");
    }

    static void check(Object o, String name) {
        if (!o.getClass().getName().equals(name)) {
            throw new AssertionError(o + " is no " + name);
        }
        SEEN.add(name);
    }

    static Object unboxed(Box box) throws ReflectiveOperationException {
        for (Field field : Box.class.getDeclaredFields()) {
            field.setAccessible(true);
            return Array.newInstance(((Class<?>) field.get(box)).getComponentType(), 1);
        }
        return null;
    }

    public static void main(String[] args) throws Exception {
        byEquals(DoubtLib.byEquals(new Equals[1]));
        byObjectsEquals(DoubtLib.byObjectsEquals(new ObjectsEquals[1]));
        byOwnMap(DoubtLib.byOwnMap(new OwnMap[1]));
        byComparator(DoubtLib.byComparator(new Comparator[1]));
        byLambda(DoubtLib.byLambda(new Lambda[1]));
        byReference(DoubtLib.byReference(new Reference[1]));
        byHandle(DoubtLib.byHandle(new Handle[1]));
        byWeakReference(DoubtLib.byWeakReference(new Weak[1]));
        byWeakKey(DoubtLib.byWeakKey(new WeakKey[1]));
        byReflection(unboxed(new Box(new Boxed[1])));
        DoubtLib.store(new Tested[1]);
        DoubtLib.isKnown(new Tested[1]);
        DoubtLib.text(new Tested[1]);
        DoubtLib.isSame(new Tested[1], new Tested[2]);
        named(DoubtLib.name(new Tested[1]));

        new Permissions().add(new OwnPermission());

        ForkJoinPool pool = new ForkJoinPool(1);
        try {
            pool.submit((Runnable) () -> {
                throw new Thrown();
            }).join();
        } catch (Thrown thrown) {
            // the copy, whose constructor has told of itself
        } finally {
            pool.shutdown();
        }
    }
}
