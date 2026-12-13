import java.util.function.Function;

/**
 * Options lambda-creation-contexts, cast-operand-filter, getter-inlining
 * all-lambda and identity-call-passthrough lambda in one analysis (px/s118
 * mg5, jar cb7). Under 1-obj each option acts on its own part: an unbound
 * getter reference called on two receivers (all-lambda puts the getter in
 * the empty context); an identity lambda called twice in main (its body
 * merges both arguments); two creations of a lambda whose static body
 * stores a captured value into a captured sink, called at one site (only
 * the creation contexts keep the sinks apart); a cast operand that holds an
 * object the cast refuses. Each probe calls run on what it gets, so a lost
 * object would lose a call edge.
 */
public class LcxMain {

    interface F {
        Object get();
    }

    public static void main(String[] args) {
        // getter-inlining all-lambda
        LcxBox b1 = new LcxBox(new LcxA());
        LcxBox b2 = new LcxBox(new LcxB());
        Function<LcxBox, Object> getter = LcxBox::get;
        atR1(getter.apply(b1));
        atR2(getter.apply(b2));
        // identity-call-passthrough lambda
        Function<Object, Object> id = x -> x;
        atI1(id.apply(new LcxA()));
        atI2(id.apply(new LcxB()));
        // lambda-creation-contexts
        LcxSink sa = new LcxSink();
        LcxSink sb = new LcxSink();
        LcxHolder ha = new LcxHolder(sa, new LcxA());
        LcxHolder hb = new LcxHolder(sb, new LcxB());
        call(ha.make());
        call(hb.make());
        atA(sa.f);
        atB(sb.f);
        // cast-operand-filter: m is used only by the cast
        Object m = mixed(args.length);
        ((LcxA) m).run();
    }

    static Object call(F f) {
        return f.get();
    }

    static Object fill(LcxSink s, Object v) {
        s.put(v);
        return v;
    }

    static Object mixed(int n) {
        return n == 0 ? new LcxA() : new LcxN();
    }

    static void atR1(Object o) {
        ((LcxRun) o).run();
    }

    static void atR2(Object o) {
        ((LcxRun) o).run();
    }

    static void atI1(Object o) {
        ((LcxRun) o).run();
    }

    static void atI2(Object o) {
        ((LcxRun) o).run();
    }

    static void atA(Object o) {
        ((LcxRun) o).run();
    }

    static void atB(Object o) {
        ((LcxRun) o).run();
    }
}

class LcxBox {

    private final Object f;

    LcxBox(Object f) {
        this.f = f;
    }

    Object get() {
        return f;
    }
}

class LcxSink {

    Object f;

    void put(Object o) {
        f = o;
    }
}

class LcxHolder {

    LcxSink sink;

    Object val;

    LcxHolder(LcxSink s, Object v) {
        sink = s;
        val = v;
    }

    LcxMain.F make() {
        LcxSink s = sink;
        Object v = val;
        return () -> LcxMain.fill(s, v);
    }
}

abstract class LcxRun {

    abstract void run();
}

class LcxA extends LcxRun {

    void run() {
    }
}

class LcxB extends LcxRun {

    void run() {
    }
}

class LcxN {
}
