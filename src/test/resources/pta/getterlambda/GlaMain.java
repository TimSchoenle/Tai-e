import java.util.function.Function;
import java.util.function.Supplier;

/**
 * Option getter-inlining all-lambda (px/s118 cx15): method references to
 * trivial instance field getters. An unbound and a bound reference are
 * called in one helper from two callers each (1-call merges the getter's
 * receivers of both callers in its call-site context); a getter overridden
 * by a method that is no getter and by a getter of another field is called
 * through one unbound reference on receivers of all three classes; a
 * reference to the functional method of the getter reference calls through
 * another lambda object. Every result drives a call, so a lost object would
 * lose a call edge.
 */
public class GlaMain {

    public static void main(String[] args) {
        GlaBox b1 = new GlaBox(new GlaA());
        GlaBox b2 = new GlaBox(new GlaB());
        // unbound method references: the first argument is the receiver
        Object r1 = GlaUse.read(GlaBox::get, b1);
        Object r2 = GlaUse.read(GlaBox::get, b2);
        ((Runnable) r1).run();
        ((Runnable) r2).run();
        // bound method references: the captured value is the receiver
        Object q1 = GlaUse.supply(b1::get);
        Object q2 = GlaUse.supply(b2::get);
        ((Runnable) q1).run();
        ((Runnable) q2).run();
        // a getter overridden in subclasses
        GlaBase base = new GlaBase(new GlaA());
        GlaBase sub = new GlaSub(new GlaB());
        GlaBase other = new GlaOther(new GlaB(), new GlaD());
        Object v1 = GlaUse.value(base);
        Object v2 = GlaUse.value(sub);
        Object v3 = GlaUse.value(other);
        ((Runnable) v1).run();
        ((Runnable) v2).run();
        ((Runnable) v3).run();
        // a method reference through another lambda object
        Function<GlaBox, Object> g = GlaBox::get;
        Function<GlaBox, Object> h = g::apply;
        Object c1 = h.apply(b1);
        ((Runnable) c1).run();
    }
}

class GlaUse {

    static Object read(Function<GlaBox, Object> f, GlaBox box) {
        return f.apply(box);
    }

    static Object supply(Supplier<Object> s) {
        return s.get();
    }

    static Object value(GlaBase x) {
        Function<GlaBase, Object> f = GlaBase::val;
        return f.apply(x);
    }
}

class GlaBox {

    private final Object f;

    GlaBox(Object f) {
        this.f = f;
    }

    Object get() {
        return f;
    }
}

class GlaBase {

    Object v;

    GlaBase(Object v) {
        this.v = v;
    }

    Object val() {
        return v;
    }
}

class GlaSub extends GlaBase {

    GlaSub(Object v) {
        super(v);
    }

    @Override
    Object val() {
        return new GlaC();
    }
}

class GlaOther extends GlaBase {

    Object w;

    GlaOther(Object v, Object w) {
        super(v);
        this.w = w;
    }

    @Override
    Object val() {
        return w;
    }
}

class GlaA implements Runnable {

    public void run() {
    }
}

class GlaB implements Runnable {

    public void run() {
    }
}

class GlaC implements Runnable {

    public void run() {
    }
}

class GlaD implements Runnable {

    public void run() {
    }
}
