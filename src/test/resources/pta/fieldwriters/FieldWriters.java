/**
 * Fixture of FieldWriterTableTest (option probe-field-writers): two store
 * statements write the listed field Holder.f (marked STORE-1 and STORE-2),
 * one writes the unlisted field Holder.g, and the test plugin
 * FieldWriterFixturePlugin adds a mock object to Holder.f and to Holder.g
 * of the objects of h2 directly.
 */
class FieldWriters {

    static Object sink;

    public static void main(String[] args) {
        Holder h1 = new Holder();
        Holder h2 = new Holder();
        Holder h = h1;
        if (args.length > 0) {
            h = h2;
        }
        Object a = new A();
        if (args.length > 1) {
            a = new B();
        }
        h.f = a; // STORE-1
        Object c = new C();
        h1.f = c; // STORE-2
        h2.g = c;
        sink = h1.f;
    }
}

class Holder {

    Object f;

    Object g;

    Object e;
}

class A {
}

class B {
}

class C {
}
