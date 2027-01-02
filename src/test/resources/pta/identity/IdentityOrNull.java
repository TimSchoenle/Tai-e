import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;

/**
 * Option identity-call-or-null: calls to methods that return their parameter
 * or null, from two callers each with its own argument, next to methods that
 * look alike but do not qualify. The program also runs on a JVM: it notes per
 * call what the call gave back.
 */
public class IdentityOrNull {

    /** Per "method#occurrence in main" the classes given back in a real run. */
    static final Map<String, Set<String>> NOTES = new LinkedHashMap<>();

    public static void main(String[] args) {
        Ob a = new ObA();
        Ob b = new ObB();
        boolean more = args.length > 0;
        Masks masks = more ? new Masks() : new OtherMasks();
        Object u0 = Masks.unmask(a);
        note("unmask#0", u0);
        Object u1 = Masks.unmask(b);
        note("unmask#1", u1);
        Object u2 = Masks.unmask(Masks.NULL_KEY);
        note("unmask#2", u2);
        Object e0 = Masks.early(a, more);
        note("early#0", e0);
        Object e1 = Masks.early(b, more);
        note("early#1", e1);
        Object f0 = masks.fixed(a);
        note("fixed#0", f0);
        Object f1 = masks.fixed(b);
        note("fixed#1", f1);
        Object n0 = Masks.nullWhenRefused(a, more);
        note("nullWhenRefused#0", n0);
        Object n1 = Masks.nullWhenRefused(b, more);
        note("nullWhenRefused#1", n1);
        // returns a field on one way
        Object m0 = Masks.mask(a);
        note("mask#0", m0);
        Object m1 = Masks.mask(null);
        note("mask#1", m1);
        // changes the parameter first
        Object c0 = Masks.changed(a, more);
        note("changed#0", c0);
        // a class overrides it
        Object o0 = masks.open(a);
        note("open#0", o0);
        // a handler returns something else
        Object h0 = Masks.otherWhenRefused(a, more);
        note("otherWhenRefused#0", h0);
        // one of two parameters
        Object t0 = Masks.either(a, b, more);
        note("either#0", t0);
        Object l0 = Masks.cast(a);
        note("cast#0", l0);
        Function<Object, Object> first = Masks::unmask;
        Object p0 = first.apply(a);
        note("apply#0", p0);
        Function<Object, Object> second = Masks::unmask;
        Object p1 = second.apply(b);
        note("apply#1", p1);
        Masks.nothing(a);
    }

    static void note(String call, Object given) {
        Set<String> classes = NOTES.computeIfAbsent(call, k -> new TreeSet<>());
        if (given != null) {
            classes.add(given.getClass().getName());
        }
    }
}

class Masks {

    static final Object NULL_KEY = new Key();

    static Object unmask(Object value) {
        return value == NULL_KEY ? null : value;
    }

    static Object early(Object value, boolean none) {
        if (none) {
            return null;
        }
        return value;
    }

    final Object fixed(Object value) {
        return value == NULL_KEY ? null : value;
    }

    static Object nullWhenRefused(Object value, boolean refuse) {
        try {
            check(refuse);
            return value;
        } catch (IllegalStateException e) {
            return null;
        }
    }

    static Object mask(Object value) {
        return value == null ? NULL_KEY : value;
    }

    static Object changed(Object value, boolean none) {
        value = new ObC();
        return none ? null : value;
    }

    Object open(Object value) {
        return value == NULL_KEY ? null : value;
    }

    static Object otherWhenRefused(Object value, boolean refuse) {
        try {
            check(refuse);
            return value == NULL_KEY ? null : value;
        } catch (IllegalStateException e) {
            return new ObC();
        }
    }

    static Object either(Object value, Object other, boolean first) {
        if (value == NULL_KEY) {
            return null;
        }
        return first ? value : other;
    }

    static Ob cast(Object value) {
        return value == NULL_KEY ? null : (Ob) value;
    }

    static Object nothing(Object value) {
        return null;
    }

    private static void check(boolean refuse) {
        if (refuse) {
            throw new IllegalStateException();
        }
    }
}

class OtherMasks extends Masks {

    @Override
    Object open(Object value) {
        return new ObC();
    }
}

class Key {
}

abstract class Ob {
}

class ObA extends Ob {
}

class ObB extends Ob {
}

class ObC extends Ob {
}
