import java.lang.reflect.Array;

/**
 * Fixture of GetClassUsesTest: the class of an array is returned through
 * methods to callers that only test it, and to one that makes an array of
 * its component class, which is reached through a chain of calls on objects.
 */
public class GetClassOrder {

    static class A {
    }

    static class B {
    }

    interface Step {
        Object go(Object array);
    }

    static class First implements Step {
        @Override
        public Object go(Object array) {
            return new Second().next().go(array);
        }

        Step next() {
            return new First();
        }
    }

    static class Second extends First {
        @Override
        Step next() {
            return new Last();
        }
    }

    static class Last implements Step {
        @Override
        public Object go(Object array) {
            return Array.newInstance(outer(array).getComponentType(), 1);
        }
    }

    static Class<?> inner(Object o) {
        return o.getClass();
    }

    static Class<?> outer(Object o) {
        return inner(o);
    }

    static Class<?> tested(Object o) {
        return o.getClass();
    }

    static boolean isArray(Object o) {
        return outer(o).isArray() && inner(o).isArray() && tested(o).isArray();
    }

    static void made(Object o) {
    }

    public static void main(String[] args) {
        isArray(new A[1]);
        made(new First().go(new B[1]));
        isArray(new B[1]);
    }
}
