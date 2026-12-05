/**
 * Two casts of one variable into another, reached by an object that passes
 * neither: the union of two filters is not a copy.
 */
class FilterPair {

    static class A {
    }

    static class B {
    }

    static class C {
    }

    public static void main(String[] args) {
        Object[] values = {new A(), new B(), new C()};
        for (Object value : values) {
            twoCasts(value);
        }
    }

    static Object twoCasts(Object y) {
        Object x = null;
        if (y instanceof A) {
            x = (A) y;
        } else if (y instanceof B) {
            x = (B) y;
        }
        return x;
    }
}
