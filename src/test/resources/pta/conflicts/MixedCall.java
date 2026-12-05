/**
 * Call sites whose receiver is an object of the class and a method reference
 * to the method of that class: one callee through a plain edge (no filter)
 * and through a lambda edge (filters of the parameter and the result type),
 * in both orders of the assignments.
 */
class MixedCall {

    interface Shape {
    }

    static class Round implements Shape {
    }

    interface F {
        Shape f(Shape s);
    }

    static class Impl implements F {
        public Shape f(Shape s) {
            return s;
        }
    }

    static class Impl2 implements F {
        public Shape f(Shape s) {
            return s;
        }
    }

    public static void main(String[] args) {
        Impl impl = new Impl();
        F plainFirst = impl;
        Shape a = plainFirst.f(new Round());
        if (args.length > 0) {
            F both = args.length > 1 ? impl : impl::f;
            a = both.f(new Round());
        }
        Impl2 impl2 = new Impl2();
        F late = impl2::f;
        if (args.length > 2) {
            late = id(impl2);
        }
        Shape b = late.f(new Round());
    }

    static F id(F f) {
        return f;
    }
}
