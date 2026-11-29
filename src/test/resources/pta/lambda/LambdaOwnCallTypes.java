import java.util.function.Function;
import java.util.function.Supplier;

/**
 * Method references called directly (not through another method reference)
 * on one receiver variable, with targets declared in classes, a superclass,
 * an interface with a superinterface, a functional interface (whose lambda
 * objects are receivers too) and java.lang.Object, on receivers of many
 * types in no order of the hierarchy. The arrays of the functions reach the
 * calls late, through chains of methods, so that many functions reach the
 * base variable at once, after the receivers. The results of the first
 * call become receivers; then further functions reach the second call,
 * on the grown receivers, with new targets.
 */
public class LambdaOwnCallTypes {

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
        Object one() {
            return this;
        }
    }

    static class A2 extends A implements Named {
        Object two() {
            return this;
        }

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
        Object bOne() {
            return this;
        }
    }

    static class B2 extends B implements Root {
        public Object root() {
            return this;
        }
    }

    static class Late extends B {
        Object late() {
            return this;
        }
    }

    static class N0 {
    }

    static class N1 {
    }

    static class N2 {
    }

    static class N3 {
        Object n() {
            return this;
        }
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
        Object n() {
            return this;
        }
    }

    static class N10 {
    }

    static class N11 {
    }

    /**
     * Makes the functions: method references, whose receiver is the argument
     * they are called with, and between them lambdas of this object, whose
     * receiver is {@code this}. So the new targets of two receiver
     * variables interleave.
     */
    static class Maker {
        Object note(Object x) {
            return this;
        }

        void more(Object[] f) {
            Function<A1, Object> m0 = A1::one;
            f[0] = m0;
            Function<Late, Object> m1 = Late::late;
            f[0] = m1;
            Function<B1, Object> m2 = B1::bOne;
            f[0] = m2;
            Function<N3, Object> m3 = N3::n;
            f[0] = m3;
            Function<A2, Object> m4 = A2::two;
            f[0] = m4;
            Function<N9, Object> m5 = N9::n;
            f[0] = m5;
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
        Object[] more = new Object[1];
        Maker maker = new Maker();
        maker.fill(f);
        maker.more(more);
        call(h9(f), o);
        again(k30(more), o);
    }

    static Object[] h1(Object[] f) {
        return f;
    }

    static Object[] h2(Object[] f) {
        return h1(f);
    }

    static Object[] h3(Object[] f) {
        return h2(f);
    }

    static Object[] h4(Object[] f) {
        return h3(f);
    }

    static Object[] h5(Object[] f) {
        return h4(f);
    }

    static Object[] h6(Object[] f) {
        return h5(f);
    }

    static Object[] h7(Object[] f) {
        return h6(f);
    }

    static Object[] h8(Object[] f) {
        return h7(f);
    }

    static Object[] h9(Object[] f) {
        return h8(f);
    }

    static Object[] k1(Object[] f) {
        return f;
    }

    static Object[] k2(Object[] f) {
        return k1(f);
    }

    static Object[] k3(Object[] f) {
        return k2(f);
    }

    static Object[] k4(Object[] f) {
        return k3(f);
    }

    static Object[] k5(Object[] f) {
        return k4(f);
    }

    static Object[] k6(Object[] f) {
        return k5(f);
    }

    static Object[] k7(Object[] f) {
        return k6(f);
    }

    static Object[] k8(Object[] f) {
        return k7(f);
    }

    static Object[] k9(Object[] f) {
        return k8(f);
    }

    static Object[] k10(Object[] f) {
        return k9(f);
    }

    static Object[] k11(Object[] f) {
        return k10(f);
    }

    static Object[] k12(Object[] f) {
        return k11(f);
    }

    static Object[] k13(Object[] f) {
        return k12(f);
    }

    static Object[] k14(Object[] f) {
        return k13(f);
    }

    static Object[] k15(Object[] f) {
        return k14(f);
    }

    static Object[] k16(Object[] f) {
        return k15(f);
    }

    static Object[] k17(Object[] f) {
        return k16(f);
    }

    static Object[] k18(Object[] f) {
        return k17(f);
    }

    static Object[] k19(Object[] f) {
        return k18(f);
    }

    static Object[] k20(Object[] f) {
        return k19(f);
    }

    static Object[] k21(Object[] f) {
        return k20(f);
    }

    static Object[] k22(Object[] f) {
        return k21(f);
    }

    static Object[] k23(Object[] f) {
        return k22(f);
    }

    static Object[] k24(Object[] f) {
        return k23(f);
    }

    static Object[] k25(Object[] f) {
        return k24(f);
    }

    static Object[] k26(Object[] f) {
        return k25(f);
    }

    static Object[] k27(Object[] f) {
        return k26(f);
    }

    static Object[] k28(Object[] f) {
        return k27(f);
    }

    static Object[] k29(Object[] f) {
        return k28(f);
    }

    static Object[] k30(Object[] f) {
        return k29(f);
    }

    @SuppressWarnings("unchecked")
    static void call(Object[] f, Object[] o) {
        Object recv = o[0];
        Function<Object, Object> g = (Function<Object, Object>) f[0];
        o[0] = g.apply(recv);
    }

    @SuppressWarnings("unchecked")
    static void again(Object[] f, Object[] o) {
        Object recv = o[0];
        Function<Object, Object> g = (Function<Object, Object>) f[0];
        g.apply(recv);
    }
}
