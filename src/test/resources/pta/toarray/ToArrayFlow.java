import java.lang.reflect.Array;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.function.IntFunction;

/**
 * Fixture of ToArrayElementsTest (s119 fx48): the elements of a list or an
 * array arrive in the typed array that toArray(T[]), toArray(IntFunction),
 * Arrays.copyOf(U[], int, Class) and Arrays.copyOfRange(U[], int, int, Class)
 * return. Each sink receives one element read from the returned array.
 * Cases P and Q (s120 fx50) make an array whose component is itself an
 * array: toArray(new P[0][]) and an application Array.newInstance(Q[].class, n).
 */
public class ToArrayFlow {

    static class A {
    }

    static class B {
    }

    static class C {
    }

    static class D {
    }

    static class E {
    }

    static class F {
    }

    static class P {
    }

    static class Q {
    }

    public static void main(String[] args) {
        // toArray(T[]) with a zero-length argument: the copyOf branch
        List<A> la = new ArrayList<>();
        la.add(new A());
        A[] ra = la.toArray(new A[0]);
        useA(ra[0]);

        // toArray(T[]) with an argument long enough: the arraycopy branch
        List<B> lb = new ArrayList<>();
        lb.add(new B());
        B[] rb = lb.toArray(new B[4]);
        useB(rb[0]);

        // Arrays.copyOf(U[], int, Class)
        C[] c = {new C()};
        C[] rc = Arrays.copyOf(c, 3, C[].class);
        useC(rc[0]);

        // Arrays.copyOfRange(U[], int, int, Class)
        D[] d = {new D()};
        D[] rd = Arrays.copyOfRange(d, 0, 1, D[].class);
        useD(rd[0]);

        // Collection.toArray(IntFunction)
        List<E> le = new ArrayList<>();
        le.add(new E());
        E[] re = le.toArray(new IntFunction<E[]>() {
            @Override
            public E[] apply(int n) {
                return new E[n];
            }
        });
        useE(re[0]);

        // toArray(T[]) with a zero-length argument from a static field
        List<F> lf = new ArrayList<>();
        lf.add(new F());
        F[] rf = lf.toArray(NO_F);
        useF(rf[0]);

        // toArray(T[]) with a zero-length array of arrays: the copyOf branch
        // makes a P[][] by Array.newInstance(P[].class, n)
        List<P[]> lp = new ArrayList<>();
        lp.add(new P[]{new P()});
        P[][] rp = lp.toArray(new P[0][]);
        useP(rp[0]);

        // Array.newInstance with an array component in application code
        Object[] oq = (Object[]) Array.newInstance(Q[].class, 1);
        oq[0] = new Q[]{new Q()};
        Q[][] rq = (Q[][]) oq;
        useQ(rq[0]);
    }

    private static final F[] NO_F = new F[0];

    static void useA(Object o) {
    }

    static void useB(Object o) {
    }

    static void useC(Object o) {
    }

    static void useD(Object o) {
    }

    static void useE(Object o) {
    }

    static void useF(Object o) {
    }

    static void useP(Object o) {
    }

    static void useQ(Object o) {
    }
}
