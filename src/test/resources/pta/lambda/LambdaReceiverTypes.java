import java.util.function.BiFunction;
import java.util.function.Function;
import java.util.function.Supplier;

/**
 * Method references called on one receiver variable through another method
 * reference ({@code Function::apply}), with targets declared in classes, a
 * superclass, an interface with a superinterface, a functional interface
 * (whose lambda objects are receivers too) and java.lang.Object, on
 * receivers of many types in no order of the hierarchy. The call is made
 * twice, so that each target is also called on its known types, and its
 * results become receivers after the first calls.
 */
public class LambdaReceiverTypes {

    interface Root {
        default Object root() {
            return this;
        }
    }

    interface Named extends Root {
        Object name();
    }

    static class A {
        Object a() {
            return this;
        }
    }

    static class A1 extends A {
    }

    static class A2 extends A implements Named {
        Object a() {
            return new A1();
        }

        public Object name() {
            return this;
        }
    }

    static class A3 extends A2 {
        public Object name() {
            return new A2();
        }

        Object three() {
            return new Late();
        }
    }

    static class B implements Named {
        Object b() {
            return this;
        }

        public Object name() {
            return this;
        }
    }

    static class B1 extends B {
    }

    static class B2 extends B implements Root {
        public Object root() {
            return this;
        }
    }

    static class Late extends B {
    }

    static class N0 {
    }

    static class N1 {
    }

    static class N2 {
    }

    static class N3 {
    }

    static class N4 {
    }

    static class N5 {
    }

    static class N6 {
    }

    static class N7 {
    }

    static class N8 {
    }

    static class N9 {
    }

    static class N10 {
    }

    static class N11 {
    }

    /**
     * Makes the functions: method references, whose receiver is the argument
     * they are called with, and between them lambdas of this object, whose
     * receiver is {@code this}. So the new targets of two receiver
     * variables interleave in the calls of one drain.
     */
    static class Maker {
        Object note(Object x) {
            return this;
        }

        void fill(Object[] f) {
            Function<A, Object> f0 = A::a;
            f[0] = f0;
            Function<Object, Object> t0 = x -> note(x);
            f[0] = t0;
            Function<A2, Object> f1 = A2::name;
            f[0] = f1;
            Function<Object, Object> t1 = x -> note(x);
            f[0] = t1;
            Function<A2, Object> f2 = A2::a;
            f[0] = f2;
            Function<Object, Object> t2 = x -> note(x);
            f[0] = t2;
            Function<A3, Object> f3 = A3::three;
            f[0] = f3;
            Function<Object, Object> t3 = x -> note(x);
            f[0] = t3;
            Function<B, Object> f4 = B::b;
            f[0] = f4;
            Function<Object, Object> t4 = x -> note(x);
            f[0] = t4;
            Function<Named, Object> f5 = Named::name;
            f[0] = f5;
            Function<Object, Object> t5 = x -> note(x);
            f[0] = t5;
            Function<Root, Object> f6 = Root::root;
            f[0] = f6;
            Function<Object, Object> f7 = Object::toString;
            f[0] = f7;
            Function<B2, Object> f8 = B2::root;
            f[0] = f8;
            Function<B, Object> f9 = B::name;
            f[0] = f9;
            Function<Supplier<Object>, Object> f10 = Supplier::get;
            f[0] = f10;
            Function<A3, Object> f11 = A3::name;
            f[0] = f11;
        }
    }

    static class SubMaker extends Maker {
    }

    public static void main(String[] args) {
        Object[] o = new Object[1];
        o[0] = new N0();
        o[0] = new B2();
        o[0] = new N1();
        o[0] = new A3();
        o[0] = new N2();
        o[0] = new N3();
        o[0] = new long[1];
        o[0] = new A1();
        o[0] = new N4();
        o[0] = new B();
        o[0] = new N5();
        o[0] = new N6();
        o[0] = new A2();
        o[0] = new N7();
        o[0] = new N8();
        o[0] = new A();
        o[0] = new N9();
        o[0] = new B1();
        o[0] = new N10();
        o[0] = new N11();
        Supplier<Object> supplier = () -> new A3();
        o[0] = supplier;
        Object[] f = new Object[1];
        Maker maker = args.length == 0 ? new Maker() : new SubMaker();
        maker.fill(f);
        BiFunction<Function<Object, Object>, Object, Object> h = Function::apply;
        // the method reference reaches its call after the functions and
        // the receivers have reached theirs
        call(h1(h), f, o);
    }

    static BiFunction<Function<Object, Object>, Object, Object> h1(
            BiFunction<Function<Object, Object>, Object, Object> h) {
        return h2(h);
    }

    static BiFunction<Function<Object, Object>, Object, Object> h2(
            BiFunction<Function<Object, Object>, Object, Object> h) {
        return h3(h);
    }

    static BiFunction<Function<Object, Object>, Object, Object> h3(
            BiFunction<Function<Object, Object>, Object, Object> h) {
        return h4(h);
    }

    static BiFunction<Function<Object, Object>, Object, Object> h4(
            BiFunction<Function<Object, Object>, Object, Object> h) {
        return h5(h);
    }

    static BiFunction<Function<Object, Object>, Object, Object> h5(
            BiFunction<Function<Object, Object>, Object, Object> h) {
        return h6(h);
    }

    static BiFunction<Function<Object, Object>, Object, Object> h6(
            BiFunction<Function<Object, Object>, Object, Object> h) {
        return h7(h);
    }

    static BiFunction<Function<Object, Object>, Object, Object> h7(
            BiFunction<Function<Object, Object>, Object, Object> h) {
        return h8(h);
    }

    static BiFunction<Function<Object, Object>, Object, Object> h8(
            BiFunction<Function<Object, Object>, Object, Object> h) {
        return h9(h);
    }

    static BiFunction<Function<Object, Object>, Object, Object> h9(
            BiFunction<Function<Object, Object>, Object, Object> h) {
        return h;
    }

    @SuppressWarnings("unchecked")
    static void call(BiFunction<Function<Object, Object>, Object, Object> h,
                     Object[] f, Object[] o) {
        Function<Object, Object> g = (Function<Object, Object>) f[0];
        Object recv = o[0];
        o[0] = h.apply(g, recv);
        h.apply(g, recv);
    }
}
