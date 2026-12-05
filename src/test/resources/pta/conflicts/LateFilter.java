/**
 * A method that casts its first parameter into the second one, and calls
 * itself through an erased method reference, which passes the first argument
 * to the second parameter through the filter of that parameter's type. The
 * reference arrives long after the objects: the second filter of the pair
 * meets a full source.
 */
class LateFilter {

    interface F<T> {
        Object f(Object a, T b);
    }

    static class Shape {
    }

    static class Round extends Shape {
    }

    static class Square extends Shape {
    }

    static class Stone {
    }

    static F current;

    public static void main(String[] args) {
        Object[] values = {new Round(), new Square(), new Stone()};
        for (Object value : values) {
            walk(value, null);
        }
        F<Shape> late = LateFilter::walk;
        current = a(b(c(d(a(b(c(d(late))))))));
    }

    static Object walk(Object from, Shape to) {
        if (from instanceof Round) {
            to = (Round) from;
        }
        F f = current;
        if (f != null) {
            f.f(from, from);
        }
        return to;
    }

    static F a(F f) {
        return f;
    }

    static F b(F f) {
        return f;
    }

    static F c(F f) {
        return f;
    }

    static F d(F f) {
        return f;
    }
}
