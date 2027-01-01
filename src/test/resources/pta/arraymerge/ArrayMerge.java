import java.lang.reflect.Array;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/**
 * Fixture of ReflectiveArrayMergeTest (s120 fx61): one Array.newInstance
 * site in make() with two component classes (A and B), and the uses of
 * its arrays that must keep their elements when the site makes one merged
 * array object: a cast to the component's array type, a typed copy whose
 * class comes from getClass on the merged array (copyOfRange(T[], int,
 * int)), Arrays.copyOf(T[], int) and clone(), and toArray(T[]) through
 * the JDK's own Array.newInstance site. Each sink receives one element
 * read from the array of its case. useString and useInts receive the
 * arrays of make() through casts no array of a reference component passes
 * (String, int[]): they must stay empty. useRow receives an element
 * loaded from the merged array into a B[] variable: only arrays, no A.
 * countSite() is the site of the object count: exactly two component
 * classes (A and B). lateSite() gets its second component class (B) only
 * once the array of the first (S) is made.
 */
public class ArrayMerge {

    static class A {
    }

    static class B {
    }

    static class G {
    }

    static class H {
    }

    static class K {
    }

    static class L {
    }

    static class S {

        void start() {
            lateSite(B.class);
        }
    }

    public static void main(String[] args) {
        // the cast to the component's array type
        A[] a = (A[]) make(A.class);
        a[0] = new A();
        useA(a[0]);
        B[] b = (B[]) make(B.class);
        b[0] = new B();
        useB(b[0]);

        // a typed copy whose class is getClass of the merged array
        G[] g = (G[]) make(G.class);
        g[0] = new G();
        G[] rg = Arrays.copyOfRange(g, 0, 1);
        useG(rg[0]);

        // Arrays.copyOf(T[], int) of the merged array
        H[] h = (H[]) make(H.class);
        h[0] = new H();
        H[] rh = Arrays.copyOf(h, 2);
        useH(rh[0]);

        // clone() of the merged array
        K[] k = (K[]) make(K.class);
        k[0] = new K();
        K[] rk = k.clone();
        useK(rk[0]);

        // toArray(T[]): the JDK's Array.newInstance site in Arrays.copyOf
        List<L> ll = new ArrayList<>();
        ll.add(new L());
        L[] rl = ll.toArray(new L[0]);
        useL(rl[0]);

        // a load from the merged array into an array-typed variable gets no
        // element of another member (here the A objects stored above), and a
        // store into what it loaded reads only array element slots
        B[][] bb = (B[][]) make(B[].class);
        bb[0] = new B[1];
        B[] row = bb[0];
        row[0] = new B();
        useRow(row);

        // checks the arrays of make() never pass: a class and a primitive array
        String s = (String) make(A.class);
        useString(s);
        int[] ints = (int[]) make(B.class);
        useInts(ints);

        // the site of the object count: exactly two component classes
        countSite(A.class);
        countSite(B.class);

        // the second component class comes after the array of the first
        S[] s2 = (S[]) lateSite(S.class);
        s2[0] = new S();
        s2[0].start();
    }

    static Object make(Class<?> component) {
        return Array.newInstance(component, 1);
    }

    static Object countSite(Class<?> component) {
        return Array.newInstance(component, 1);
    }

    static Object lateSite(Class<?> component) {
        return Array.newInstance(component, 1);
    }

    static void useA(Object o) {
    }

    static void useB(Object o) {
    }

    static void useG(Object o) {
    }

    static void useH(Object o) {
    }

    static void useK(Object o) {
    }

    static void useL(Object o) {
    }

    static void useString(Object o) {
    }

    static void useRow(Object o) {
    }

    static void useInts(Object o) {
    }
}
