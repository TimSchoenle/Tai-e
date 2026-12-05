/**
 * Two statements of one method that assign one variable to another, at
 * least one of them with a cast: one pair of pointers, two transfers.
 */
class CastPairs {

    static class A {
    }

    static class B {
    }

    public static void main(String[] args) {
        Object[] values = {new A(), new B()};
        for (Object value : values) {
            castThenCopy(value);
            copyThenCast(value);
            twoCasts(value);
            recursiveParameter(2, value, null);
            recursiveResult(2, value);
        }
    }

    static Object castThenCopy(Object y) {
        Object x;
        if (y instanceof A) {
            x = (A) y;
        } else {
            x = y;
        }
        return x;
    }

    static Object copyThenCast(Object y) {
        Object x;
        if (y instanceof B) {
            x = y;
        } else {
            x = (A) y;
        }
        return x;
    }

    static Object twoCasts(Object y) {
        Object x;
        if (y instanceof A) {
            x = (A) y;
        } else {
            x = (B) y;
        }
        return x;
    }

    static Object recursiveParameter(int n, Object a, Object b) {
        if (a instanceof A) {
            b = (A) a;
        }
        if (n > 0) {
            recursiveParameter(n - 1, a, a);
        }
        return b;
    }

    static Object recursiveResult(int n, Object p) {
        Object x = p;
        Object r = null;
        if (p instanceof A) {
            r = (A) x;
        } else if (n > 0) {
            r = recursiveResult(n - 1, x);
        }
        use(r);
        return x;
    }

    static void use(Object o) {
    }
}
