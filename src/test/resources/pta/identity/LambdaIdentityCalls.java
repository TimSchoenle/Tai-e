import java.util.function.BiFunction;
import java.util.function.Function;
import java.util.function.Supplier;

/**
 * Option identity-call-passthrough lambda (px/s118 cx9): lambda call edges
 * into an implementation method that returns a parameter unchanged (a
 * non-capturing lambda, a lambda whose identity parameter follows a captured
 * one, a static, a bound and an unbound method reference, a method reference
 * through another lambda object, a captured value returned by a supplier, a
 * lambda whose parameter type is narrower than the functional method's),
 * each called with two objects, next to a lambda that is no identity. The
 * results drive further calls, so a lost object would lose a call edge.
 */
public class LambdaIdentityCalls {

    public static void main(String[] args) {
        LidA a = new LidA();
        LidB b = new LidB();
        // a non-capturing identity lambda, two callers
        Function<Object, Object> f = x -> x;
        Object fa = f.apply(a);
        Object fb = f.apply(b);
        ((Runnable) fa).run();
        ((Runnable) fb).run();
        // a captured variable before the identity parameter
        Function<Object, Object> tagged = LidIds.tagged("t");
        Object ta = tagged.apply(a);
        Object tb = tagged.apply(b);
        ((Runnable) ta).run();
        // a static method reference
        Function<Object, Object> s = LidIds::sid;
        Object sa = s.apply(a);
        Object sb = s.apply(b);
        ((Runnable) sb).run();
        // a bound method reference: the captured receiver goes to this
        LidIds ids = new LidIds();
        Function<Object, Object> bound = ids::id;
        Object ba = bound.apply(a);
        Object bb = bound.apply(b);
        ((Runnable) ba).run();
        // an unbound method reference: the first argument is the receiver
        BiFunction<LidIds, Object, Object> unbound = LidIds::id;
        Object ua = unbound.apply(ids, a);
        Object ub = unbound.apply(ids, b);
        ((Runnable) ub).run();
        // a method reference to the functional method of the identity lambda
        Function<Object, Object> chained = f::apply;
        Object ca = chained.apply(a);
        Object cb = chained.apply(b);
        ((Runnable) ca).run();
        // no identity
        Function<Object, Object> fresh = x -> new LidC();
        Object na = fresh.apply(a);
        ((Runnable) na).run();
        // a parameter narrower than the functional method's: the spun class
        // casts the argument, so an object of another type never comes back
        Function<LidA, Object> narrow = (LidA x) -> x;
        Function raw = narrow;
        Object wa = narrow.apply(a);
        Object wb = raw.apply(b);
        LidIds.sink(wb);
        // a captured value returned by a supplier, called at one call site
        Object qa = LidIds.get(LidIds.constant(a));
        Object qb = LidIds.get(LidIds.constant(b));
        ((Runnable) qa).run();
        PTAAssert.notEmpty(fa, fb, ta, tb, sa, sb, ba, bb, ua, ub, ca, cb, na, wa, qa, qb);
        PTAAssert.reachable("<LidA: void run()>", "<LidB: void run()>", "<LidC: void run()>");
    }
}

class LidIds {

    static Function<Object, Object> tagged(Object tag) {
        return x -> {
            if (tag == null) {
                throw new IllegalStateException();
            }
            return x;
        };
    }

    static void sink(Object o) {
    }

    static Object sid(Object x) {
        return x;
    }

    Object id(Object x) {
        return x;
    }

    static Supplier<Object> constant(Object v) {
        return () -> v;
    }

    static Object get(Supplier<Object> supplier) {
        return supplier.get();
    }
}

class LidA implements Runnable {
    public void run() {
    }
}

class LidB implements Runnable {
    public void run() {
    }
}

class LidC implements Runnable {
    public void run() {
    }
}
