import java.lang.reflect.Array;
import java.util.Arrays;

/**
 * Fixture of ArrayReturnTypesTest: bodies that serve calls with arrays of
 * different types. Each sink gets the array that one call returns, or an
 * element of it.
 */
public class ArrayReturns {

    static class A {

        void start() {
            // a second type of the argument of grownLate, found only here
            late = new C[1];
            late[0] = new C();
        }
    }

    static class B {
    }

    static class C {
    }

    static class D {

        void after() {
            // reached only by an array let through for an unknown argument,
            // and unknown itself
            useRound(second(unknown()));
        }
    }

    interface Maker {

        Object[] make(Object[] a);
    }

    static class Grower implements Maker {

        public Object[] make(Object[] a) {
            return grow(a);
        }
    }

    static class Keeper implements Maker {

        public Object[] make(Object[] a) {
            return a.length > 3 ? a : kept;
        }
    }

    static Object[] kept;

    static Object[] late;

    public static void main(String[] args) {
        A[] a = new A[1];
        a[0] = new A();
        B[] b = new B[1];
        b[0] = new B();

        // the parameter or a longer copy of it
        useGrownA(grow(a));
        useGrownB(grow(b));
        useElementA(grow(a)[0]);

        // a new array of the class of the parameter, filled from elsewhere
        useSameA(sameType(a, 3));
        useSameB(sameType(b, 3));

        // through a second body of this kind
        useTwiceA(twice(a));
        useTwiceB(twice(b));

        // the argument gets another type after the call is linked
        late = a;
        a[0].start();
        useLate(grow(late));
        // the array for that type is there already, made for another call
        freshOf(new C[1]);
        useLateFresh(freshOf(late));

        // not of the parameter's type: a second parameter, a field, a new Object[]
        kept = b;
        useEither(either(a, b));
        useKept(orKept(a));
        useFresh(orFresh(a));

        // null comes back whatever the argument holds, and a null in the
        // argument is no type of an array
        useOrNull(orNull(a));
        useNullOnly(orNull(null));

        // nothing is known of an argument that holds nothing
        useUnknown(orNull(unknown()));

        // what is let through makes a call that needs the same again
        D[] d = new D[1];
        d[0] = new D();
        first(d);
        second(b);
        ((D) first(unknown())[0]).after();

        // null by a statement: an object of its own for who asks for it
        useSetNull(setNull(a));
        useSetNullOnly(setNull(null));
        useOtherSetNull(setNull(b));

        // a clone has the type of the array, not of the variable
        useClonedA(cloned(a));
        useClonedB(cloned(b));

        // an argument of two types, one merged array when such are merged
        useWide(grow((Object[]) Array.newInstance(args.length > 0 ? A.class : B.class, 1)));

        // two targets: one gives arrays of the argument's type, the other
        // whatever its field holds; the C[] of the first belongs to another call
        new Grower().make(new C[1]);
        Maker maker = args.length > 0 ? new Grower() : new Keeper();
        useMade(maker.make(a));

        // copies into an array of a constant type
        Object[] mixed = new Object[2];
        mixed[0] = new A();
        mixed[1] = new B();
        Object[] asObjects = Arrays.copyOf(mixed, 2, Object[].class);
        useAsObjects(asObjects);
        A[] asA = Arrays.copyOf(mixed, 1, A[].class);
        useAsA(asA);
        useElementAsA(asA[0]);
        useAsB(Arrays.copyOfRange(mixed, 1, 2, B[].class));
        // the class is no constant here
        useAsked(Arrays.copyOf(mixed, 1, args.length > 0 ? A[].class : B[].class));
    }

    static Object[] grow(Object[] a) {
        if (a.length == 0) {
            a = Arrays.copyOf(a, 2);
        }
        return a.length > 5 ? a : Arrays.copyOf(a, a.length + 1);
    }

    static Object[] sameType(Object[] a, int size) {
        Object[] result = a.length >= size ? a
                : (Object[]) Array.newInstance(a.getClass().getComponentType(), size);
        return result;
    }

    static Object[] twice(Object[] a) {
        return grow(sameType(a, 2));
    }

    static Object[] cloned(Object[] a) {
        return a.clone();
    }

    static Object[] either(Object[] a, Object[] b) {
        return a.length > 3 ? a : b;
    }

    static Object[] orKept(Object[] a) {
        return a.length > 3 ? a : kept;
    }

    static Object[] orFresh(Object[] a) {
        if (a.length > 3) {
            return a;
        }
        return new Object[1];
    }

    static Object[] orNull(Object[] a) {
        if (a == null || a.length > 3) {
            return null;
        }
        return a;
    }

    static Object[] freshOf(Object[] a) {
        return (Object[]) Array.newInstance(a.getClass().getComponentType(), 1);
    }

    static void useGrownA(Object o) {
    }

    static void useGrownB(Object o) {
    }

    static void useElementA(Object o) {
    }

    static void useSameA(Object o) {
    }

    static void useSameB(Object o) {
    }

    static void useTwiceA(Object o) {
    }

    static void useTwiceB(Object o) {
    }

    static void useLate(Object o) {
    }

    static void useLateFresh(Object o) {
    }

    static void useOrNull(Object o) {
    }

    static void useNullOnly(Object o) {
    }

    static Object[] setNull(Object[] a) {
        Object[] found = null;
        if (a != null && a.length < 3) {
            found = a;
        }
        return found;
    }

    static void useSetNull(Object o) {
    }

    static void useSetNullOnly(Object o) {
    }

    static void useOtherSetNull(Object o) {
    }

    static Object[] first(Object[] a) {
        return a.length > 3 ? a : Arrays.copyOf(a, 4);
    }

    static Object[] second(Object[] a) {
        return a.length > 3 ? a : Arrays.copyOf(a, 4);
    }

    static void useRound(Object o) {
    }

    static native Object[] unknown();

    static void useUnknown(Object o) {
    }

    static void useClonedA(Object o) {
    }

    static void useClonedB(Object o) {
    }

    static void useWide(Object o) {
    }

    static void useMade(Object o) {
    }

    static void useEither(Object o) {
    }

    static void useKept(Object o) {
    }

    static void useFresh(Object o) {
    }

    static void useAsObjects(Object o) {
    }

    static void useAsA(Object o) {
    }

    static void useElementAsA(Object o) {
    }

    static void useAsB(Object o) {
    }

    static void useAsked(Object o) {
    }
}
