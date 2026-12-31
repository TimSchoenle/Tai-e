/**
 * Three variables hold the same large set, and each is stored into arrays of
 * two element types. The arrays are found only at the end of a chain of
 * calls, when the variables hold the set already; the set grows once more
 * after the first stores.
 */
class SharedStores {

    static Object value;

    static Object[] arrays;

    static Object read;

    public static void main(String[] args) {
        value = new P1();
        value = new P1();
        value = new P2();
        value = new P2();
        value = new Q();
        value = new Q();
        value = new Q();
        value = new Q();
        value = new Q();
        value = new Q();
        value = new Q();
        value = new Q();
        first();
        second();
        third();
        new L1().run();
        ((P) read).run();
    }

    static void first() {
        Object v = value;
        Object[] a = arrays;
        a[0] = v;
        read = a[0];
    }

    static void second() {
        Object v = value;
        Object[] a = arrays;
        a[0] = v;
        a[0].toString();
    }

    static void third() {
        Object v = value;
        Object[] a = arrays;
        a[0] = v;
    }
}

class L1 {
    void run() {
        new L2().run();
    }
}

class L2 {
    void run() {
        new L3().run();
    }
}

class L3 {
    void run() {
        new L4().run();
    }
}

class L4 {
    void run() {
        SharedStores.arrays = new P[1];
        SharedStores.arrays = new P2[1];
    }
}

class P {

    void run() {
        SharedStores.value = new P2();
    }

    @Override
    public String toString() {
        return "p";
    }
}

class P1 extends P {
}

class P2 extends P {

    @Override
    public String toString() {
        SharedStores.arrays = new P[2];
        return "p2";
    }
}

class Q {
}
