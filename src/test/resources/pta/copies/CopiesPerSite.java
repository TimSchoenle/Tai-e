import java.util.Arrays;

/**
 * Two arrays and two objects, each cloned at its own call site, and one
 * array copied with Arrays.copyOf; each copy gets a store of its own. With
 * option copies-per-call-site a copy holds the elements of its own source
 * (and its own stores) and a source keeps its elements; without it every
 * clone call returns every cloned object and a store into a copy writes
 * into its source.
 */
public class CopiesPerSite implements Cloneable {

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

    Object f;

    public static void main(String[] args) throws CloneNotSupportedException {
        Object[] a = {new A()};
        Object[] b = {new B()};
        Object[] ca = a.clone();
        Object[] cb = b.clone();
        ca[0] = new C();
        Object[] da = Arrays.copyOf(a, 2);
        da[1] = new D();
        CopiesPerSite x = new CopiesPerSite();
        x.f = new E();
        CopiesPerSite y = new CopiesPerSite();
        y.f = new F();
        CopiesPerSite cx = (CopiesPerSite) x.clone();
        CopiesPerSite cy = (CopiesPerSite) y.clone();
        useA(a[0]);
        useB(b[0]);
        useCa(ca[0]);
        useCb(cb[0]);
        useDa(da[1]);
        useCx(cx.f);
        useCy(cy.f);
    }

    static void useA(Object o) {
    }

    static void useB(Object o) {
    }

    static void useCa(Object o) {
    }

    static void useCb(Object o) {
    }

    static void useDa(Object o) {
    }

    static void useCx(Object o) {
    }

    static void useCy(Object o) {
    }
}
