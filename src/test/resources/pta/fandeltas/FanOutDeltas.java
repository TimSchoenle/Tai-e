class FanOutDeltas {
    static Object f;

    public static void main(String[] args) {
        f = new D();
        Object o = f;
        C c1 = (C) o;
        C c2 = (C) o;
        C c3 = (C) o;
        C c4 = (C) o;
        D d1 = (D) o;
        D d2 = (D) o;
        D d3 = (D) o;
        D d4 = (D) o;
        // dispatched only after the first delta of o has reached c1
        c1.second();
    }
}

class C {
    void second() {
    }
}

class D extends C {
    // the second delta of o: a new object through f
    @Override
    void second() {
        FanOutDeltas.f = new D();
    }
}
