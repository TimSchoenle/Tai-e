import java.lang.invoke.VarHandle;
import java.lang.reflect.Field;

/**
 * A variable of an interface type that holds an object of another type: the
 * result of a signature polymorphic call, which has no checkcast (the test's
 * plugin passes the call's argument to it). It is stored into one field by a
 * statement (no filter) and by Field.set (the filter of the field's type),
 * in both orders.
 */
class PolymorphicStore {

    interface I {
    }

    static class Yes implements I {
    }

    static class No {
    }

    static class Holder {
        I first;

        I second;
    }

    static VarHandle handle;

    public static void main(String[] args) throws Exception {
        Object raw = new Yes();
        if (args.length > 0) {
            raw = new No();
        }
        I v = (I) handle.get(raw);
        Holder holder = new Holder();
        holder.first = v;
        Field f = Holder.class.getDeclaredField("first");
        f.set(holder, v);
        // the store statement gets its base only after the reflective store
        Field s = Holder.class.getDeclaredField("second");
        s.set(holder, v);
        a(b(c(d(a(b(c(d(holder)))))))).second = v;
    }

    static Holder a(Holder h) {
        return h;
    }

    static Holder b(Holder h) {
        return h;
    }

    static Holder c(Holder h) {
        return h;
    }

    static Holder d(Holder h) {
        return h;
    }
}
