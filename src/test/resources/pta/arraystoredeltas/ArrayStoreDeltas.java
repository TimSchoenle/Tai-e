class ArrayStoreDeltas {

    static Object[] f;

    static Object g;

    public static void main(String[] args) {
        g = new B();
        Object[] arr = f;
        Object x = g;
        arr[0] = x;
        // each level is reached by a dispatch on a new receiver, so the
        // arrays reach arr in separate deltas, and x grows in the middle
        new L1().run();
    }
}

class L1 {
    void run() {
        ArrayStoreDeltas.f = new A[1];
        new L2().run();
    }
}

class L2 {
    void run() {
        ArrayStoreDeltas.f = new A[1];
        new L3().run();
    }
}

class L3 {
    void run() {
        ArrayStoreDeltas.f = new A[1];
        ArrayStoreDeltas.g = new C();
        new L4().run();
    }
}

class L4 {
    void run() {
        ArrayStoreDeltas.f = new A[1];
        new L5().run();
    }
}

class L5 {
    void run() {
        ArrayStoreDeltas.f = new A[1];
        new L6().run();
    }
}

class L6 {
    void run() {
        ArrayStoreDeltas.f = new A[1];
    }
}

class A {
}

class B extends A {
}

class C extends A {
}
