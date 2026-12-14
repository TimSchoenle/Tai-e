class ArrayStoreGrowth {

    static Object[] f;

    static Object g;

    public static void main(String[] args) {
        Object[] arr = f;
        Object x = g;
        arr[0] = x;
        Object[] copy = new Object[1];
        copy[0] = arr[0];
        // each level is reached by a dispatch on a new receiver, so the
        // stored objects and the arrays reach x and arr in separate deltas:
        // x grows from a small set to a large one between the arrays of
        // each element type, and the results of the filters of A (large in
        // the end), B (small) and Object (every object) grow with it
        new G1().run();
    }
}

class G1 {
    void run() {
        ArrayStoreGrowth.g = new D();
        ArrayStoreGrowth.f = new A[1];
        new G2().run();
    }
}

class G2 {
    void run() {
        ArrayStoreGrowth.g = new C();
        ArrayStoreGrowth.f = new B[1];
        ArrayStoreGrowth.f = new Object[1];
        new G3().run();
    }
}

class G3 {
    void run() {
        ArrayStoreGrowth.g = new B();
        ArrayStoreGrowth.g = new D();
        ArrayStoreGrowth.f = new A[1];
        new G4().run();
    }
}

class G4 {
    void run() {
        ArrayStoreGrowth.g = new C();
        ArrayStoreGrowth.f = new B[1];
        new G5().run();
    }
}

class G5 {
    void run() {
        ArrayStoreGrowth.g = new D();
        ArrayStoreGrowth.g = new B();
        ArrayStoreGrowth.f = new A[1];
        ArrayStoreGrowth.f = new Object[1];
        new G6().run();
    }
}

class G6 {
    void run() {
        ArrayStoreGrowth.g = new C();
        ArrayStoreGrowth.g = new D();
        ArrayStoreGrowth.f = new B[1];
        new G7().run();
    }
}

class G7 {
    void run() {
        ArrayStoreGrowth.g = new C();
        ArrayStoreGrowth.f = new A[1];
        new G8().run();
    }
}

class G8 {
    void run() {
        ArrayStoreGrowth.g = new D();
        ArrayStoreGrowth.g = new B();
        ArrayStoreGrowth.f = new B[1];
        ArrayStoreGrowth.f = new Object[1];
        new G9().run();
    }
}

class G9 {
    void run() {
        ArrayStoreGrowth.g = new C();
        ArrayStoreGrowth.g = new C();
        ArrayStoreGrowth.f = new A[1];
        new G10().run();
    }
}

class G10 {
    void run() {
        ArrayStoreGrowth.g = new D();
        ArrayStoreGrowth.f = new B[1];
        new G11().run();
    }
}

class G11 {
    void run() {
        ArrayStoreGrowth.g = new C();
        ArrayStoreGrowth.g = new B();
        ArrayStoreGrowth.f = new A[1];
        ArrayStoreGrowth.f = new Object[1];
        new G12().run();
    }
}

class G12 {
    void run() {
        ArrayStoreGrowth.g = new C();
        ArrayStoreGrowth.g = new D();
        ArrayStoreGrowth.f = new B[1];
        new G13().run();
    }
}

class G13 {
    void run() {
        ArrayStoreGrowth.g = new C();
        ArrayStoreGrowth.f = new A[1];
        new G14().run();
    }
}

class G14 {
    void run() {
        ArrayStoreGrowth.g = new D();
        ArrayStoreGrowth.f = new B[1];
        ArrayStoreGrowth.f = new Object[1];
    }
}

class A {
}

class B extends A {
}

class C extends A {
}

class D {
}
