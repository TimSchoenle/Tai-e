import java.lang.reflect.Array;

/**
 * Fixture of ReflectiveArrayMergeOrderTest (s120 od1): make() holds one
 * Array.newInstance site with four component classes. B reaches it through
 * a chain of static fields, C, D and E directly, so the order in which the
 * four arrive depends on the solver's work list order. copy() makes a typed
 * copy of the B[] array. Storing the X in it throws an ArrayStoreException at
 * run time, so no real run reaches X.hashCode(): the analysis does only where
 * the copy is a merged array, which takes every element.
 */
public class ArrayMergeOrder {

    static class B {
    }

    static class C {
    }

    static class D {
    }

    static class E {
    }

    static class X {
        @Override
        public int hashCode() {
            return 1;
        }
    }

    static Class<?> b0;
    static Class<?> b1;
    static Class<?> b2;
    static Class<?> b3;
    static Class<?> b4;
    static Class<?> b5;

    public static void main(String[] args) {
        b0 = B.class;
        b1 = b0;
        b2 = b1;
        b3 = b2;
        b4 = b3;
        b5 = b4;
        B[] b = (B[]) make(b5);
        make(C.class);
        make(D.class);
        make(E.class);
        Object[] copied = copy(b);
        copied[0] = new X();
        Object first = copied[0];
        first.hashCode();
    }

    static Object make(Class<?> component) {
        return Array.newInstance(component, 1);
    }

    static Object[] copy(Object[] array) {
        return (Object[]) Array.newInstance(array.getClass().getComponentType(), 1);
    }
}
