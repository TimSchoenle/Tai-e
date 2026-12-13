/**
 * Fixture of FieldWriterTableTest (option probe-field-writers): the base
 * of LATE-1 and LATE-2 comes back from a call, so their store edges are
 * added after the stored values hold their objects (the initial flow of
 * the edge carries them); LATE-2 stores an object that EARLY stored into
 * the same base already. The test plugin FieldWriterFixturePlugin adds a
 * mock object to LHolder.f of the objects of h2 directly.
 */
class LateWriters {

    public static void main(String[] args) {
        LHolder h1 = new LHolder();
        LHolder h2 = new LHolder();
        Object c = new LC();
        h1.f = c; // EARLY
        Object d = new LD();
        LHolder late = pass(h1);
        late.f = d; // LATE-1
        late.f = c; // LATE-2
        h2.g = d;
    }

    static LHolder pass(LHolder h) {
        return h;
    }
}

class LHolder {

    Object f;

    Object g;
}

class LC {
}

class LD {
}
