/**
 * Fixture of ArraySelfStoresTest (option array-self-stores): stores that
 * write into an array a value read from the same array, under a
 * context-insensitive analysis that merges every array passed to one
 * method.
 */
class SelfStores {

    static Object sinkX;

    static Object sinkY;

    static Object sinkQ;

    static Object sinkE;

    static Object sinkG;

    static Object sinkK;

    static boolean more;

    static Object[] afterG;

    static Object afterK;

    public static void main(String[] args) {
        Object[] xs = new Object[2];
        xs[0] = new A();
        Object[] ys = new Object[2];
        ys[0] = new B();
        swap(xs);
        swap(ys);
        shift(xs);
        shift(ys);
        viaCopy(xs);
        viaCopy(ys);
        sinkX = xs[1];
        sinkY = ys[1];

        // the parameter is assigned in the body: the store is kept
        Object[] ps = new Object[2];
        ps[0] = new C();
        Object[] qs = new Object[2];
        qs[0] = new D();
        reassigned(ps, qs);
        sinkQ = qs[1];

        // the base is defined inside a loop: the store is kept
        Object[] es = new Object[2];
        es[0] = new E();
        Object[] fs = new Object[2];
        fs[0] = new F();
        Object[][] rows = new Object[2][];
        rows[0] = es;
        rows[1] = fs;
        inLoop(rows);
        sinkE = es[1];

        // the parameter is reassigned in a loop between the load and the
        // store: the store is kept
        Object[] gs = new Object[2];
        gs[0] = new G();
        afterG = new Object[2];
        loopCarried(gs);
        sinkG = afterG[1];

        // the same, the load through a copy and the reassignment a cast
        Object[] ks = new Object[2];
        ks[0] = new K();
        afterK = new Object[2];
        loopCarriedCast(ks);
        sinkK = ((Object[]) afterK)[1];
    }

    /** Self stores of a parameter: through a temporary and through a local. */
    static void swap(Object[] a) {
        Object t = a[0];
        a[0] = a[1];
        a[1] = t;
    }

    /** A self copy by the arraycopy model. */
    static void shift(Object[] a) {
        System.arraycopy(a, 0, a, 1, 1);
    }

    /** Base and value reach the parameter through a copy and a cast. */
    static void viaCopy(Object[] p) {
        Object[] a = p;
        Object o = a[0];
        Marker m = (Marker) o;
        p[1] = m;
        a[1] = p[0];
    }

    static void reassigned(Object[] a, Object[] b) {
        Object t = a[0];
        a = b;
        a[1] = t;
    }

    static void inLoop(Object[][] rows) {
        for (int i = 0; i < rows.length; i++) {
            Object[] r = rows[i];
            Object t = r[0];
            r[1] = t;
        }
    }

    /** Each turn writes the element read from one array into the next array. */
    static void loopCarried(Object[] a) {
        while (more) {
            Object t = a[0];
            a = nextG(a);
            a[1] = t;
        }
    }

    static Object[] nextG(Object[] a) {
        return afterG;
    }

    static void loopCarriedCast(Object[] a) {
        while (more) {
            Object[] c = a;
            Object t = c[0];
            a = (Object[]) nextK(c);
            a[1] = t;
        }
    }

    static Object nextK(Object[] a) {
        return afterK;
    }
}

interface Marker {
}

class A implements Marker {
}

class B implements Marker {
}

class C {
}

class D {
}

class E {
}

class F {
}

class G {
}

class K {
}
