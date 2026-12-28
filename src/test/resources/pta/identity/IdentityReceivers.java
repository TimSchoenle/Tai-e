import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

/**
 * Option identity-call-receiver: calls to methods that return their receiver
 * (final, private, after a check that throws, asSubclass of Class), from two
 * callers each with its own receiver, next to methods that look alike but do
 * not qualify (one that a class overrides, one that returns the receiver or
 * an argument). The program also runs on a JVM: it notes per call what the
 * call gave back.
 */
public class IdentityReceivers {

    /** Per "method#occurrence in main" the classes given back in a real run. */
    static final Map<String, Set<String>> NOTES = new LinkedHashMap<>();

    public static void main(String[] args) {
        Rec a = new RecA();
        Rec b = new RecB();
        Rec both = args.length > 0 ? a : b;
        Object m0 = a.me();
        note("me#0", m0);
        ((Rec) m0).run();
        Object m1 = b.me();
        note("me#1", m1);
        ((Rec) m1).run();
        Object m2 = both.me();
        note("me#2", m2);
        ((Rec) m2).run();
        Object c0 = a.checked(RecA.class);
        note("checked#0", c0);
        Object c1 = b.checked(RecB.class);
        note("checked#1", c1);
        Object t0 = a.throughPrivate();
        note("throughPrivate#0", t0);
        // RecB overrides it and returns another object
        Object o0 = a.open();
        note("open#0", o0);
        Object o1 = b.open();
        note("open#1", o1);
        Object e0 = a.either(b, args.length > 0);
        note("either#0", e0);
        Object k0 = RecA.class.asSubclass(Rec.class);
        note("asSubclass#0", k0);
        Object k1 = RecB.class.asSubclass(Rec.class);
        note("asSubclass#1", k1);
        // chained, as a builder is used
        Object n0 = b.me().me();
        note("me#4", n0);
    }

    static void note(String call, Object given) {
        String name = given instanceof Class ? "class " + ((Class<?>) given).getName()
                : given.getClass().getName();
        NOTES.computeIfAbsent(call, k -> new TreeSet<>()).add(name);
    }
}

abstract class Rec {

    final Rec me() {
        return this;
    }

    final Rec checked(Class<?> type) {
        if (!type.isInstance(this)) {
            throw new ClassCastException();
        }
        return this;
    }

    Rec open() {
        return this;
    }

    final Rec either(Rec other, boolean self) {
        return self ? this : other;
    }

    final Rec throughPrivate() {
        return hidden();
    }

    private Rec hidden() {
        return this;
    }

    abstract void run();
}

class RecA extends Rec {

    @Override
    void run() {
    }
}

class RecB extends Rec {

    @Override
    Rec open() {
        return new RecC();
    }

    @Override
    void run() {
    }
}

class RecC extends Rec {

    @Override
    void run() {
    }
}
