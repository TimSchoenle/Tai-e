import java.lang.reflect.Array;

/**
 * Fixture of ArrayReturnTypesTest: the class of a new array comes out of a
 * loop that asks for the class of the elements again and again.
 */
public class CircledClasses {

    static class A {
    }

    static class B {
    }

    public static void main(String[] args) {
        A[] a = new A[1];
        boolean some = args.length > 0;
        useB(grow(new B[1]));

        Class<?> known = new A[1][1].getClass();
        while (known.isArray()) {
            known = known.getComponentType();
        }
        useOpenInnermost(grow(some ? a : (Object[]) Array.newInstance(known, 1)));

        Class<?> unknown = unknown().getClass();
        while (unknown.isArray()) {
            unknown = unknown.getComponentType();
        }
        useOpenInnermostUnknown(grow(some ? a : (Object[]) Array.newInstance(unknown, 1)));

        // through two variables
        Class<?> outer = new A[1][1].getClass();
        while (outer.isArray()) {
            Class<?> inner = outer.getComponentType();
            useClass(inner);
            outer = inner;
        }
        useOpenTwoVariables(grow(some ? a : (Object[]) Array.newInstance(outer, 1)));

        // the array itself in the circle, two steps down and one up
        Object[] deep = a;
        while (deep.length > args.length) {
            deep = (Object[]) Array.newInstance(
                    deep.getClass().getComponentType().getComponentType(), 1);
        }
        useOpenTwoStepsDown(grow(deep));

        // one step down and one up: no bound grows, and all is known
        Object[] same = a;
        while (same.length > args.length) {
            same = (Object[]) Array.newInstance(same.getClass().getComponentType(), 1);
        }
        useKnownSame(grow(same));
    }

    static Object[] grow(Object[] a) {
        return a.length > 3 ? a : a.clone();
    }

    static native Object[] unknown();

    static void useB(Object o) {
    }

    static void useClass(Class<?> c) {
    }

    static void useOpenInnermost(Object o) {
    }

    static void useOpenInnermostUnknown(Object o) {
    }

    static void useOpenTwoVariables(Object o) {
    }

    static void useOpenTwoStepsDown(Object o) {
    }

    static void useKnownSame(Object o) {
    }
}
