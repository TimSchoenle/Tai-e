import java.util.function.Supplier;

/**
 * Option getter-inlining: calls of trivial instance field getters on one
 * receiver per caller context, on merged receivers, through dispatch (a
 * trivial getter, its trivial override of another field, its non-trivial
 * override that calls it through super), of a class with call-site contexts
 * (Cell), of a class outside the scopes (Plain), of a getter a plugin
 * ignores (Ignored), of a getter that a method reference calls too
 * (Box#peek) and of a getter on an allocated and on an entry receiver (Ent,
 * whose go() the test plugin adds as an entry point) and of a getter on a
 * reflectively allocated receiver, a mock object (Refl). The results drive
 * further calls, so a lost object would lose a call edge. Under
 * cs:1-scopeLike the classes Gin*, Use, Box, Base, Sub1, Sub2, Ignored and
 * Ent take object contexts, Cell takes call-site contexts and every other
 * class the empty context.
 */
public class GinMain {

    public static void main(String[] args) throws Exception {
        Box b1 = new Box();
        b1.v = new GinA();
        b1.w = new GinC();
        Box b2 = new Box();
        b2.v = new GinB();
        b2.w = new GinD();
        // one call site, one receiver per caller context
        Use u1 = new Use();
        Use u2 = new Use();
        ((Runnable) u1.read(b1)).run();
        ((Runnable) u2.read(b2)).run();
        // merged receivers
        Box m = args.length > 0 ? b1 : b2;
        ((Runnable) m.get()).run();
        // dispatch: a trivial getter, its trivial and its non-trivial override
        Base k = args.length > 1 ? new Base(new GinA())
                : args.length > 2 ? new Sub1(new GinB(), new GinC()) : new Sub2(new GinD());
        Object dispatched = k.val();
        ((Runnable) dispatched).run();
        // a class with call-site contexts, from two call sites
        Cell c1 = new Cell(new GinA());
        Cell c2 = new Cell(new GinB());
        ((Runnable) c1.get()).run();
        ((Runnable) c2.get()).run();
        // a class outside the scopes
        Plain p1 = new Plain(new GinC());
        Plain p2 = new Plain(new GinD());
        Object fromPlain = p1.get();
        ((Runnable) fromPlain).run();
        ((Runnable) p2.get()).run();
        // a getter a plugin ignores
        Ignored ignored = new Ignored();
        ignored.v = new GinA();
        Object fromIgnored = ignored.get();
        keep(fromIgnored);
        // a getter on an allocated receiver; Ent#go (an entry) calls it on
        // the entry receiver
        Ent ent = new Ent();
        ent.v = new GinA();
        ent.go();
        keep("text");
        // a getter called directly and through a method reference
        ((Runnable) b2.peek()).run();
        Supplier<Object> s = b1::peek;
        ((Runnable) s.get()).run();
        // a getter on a reflectively allocated receiver (a mock object)
        Refl refl = (Refl) Class.forName("Refl").newInstance();
        refl.v = new GinB();
        Object fromRefl = refl.get();
        ((Runnable) fromRefl).run();
    }

    static void keep(Object o) {
    }
}

class Use {
    Object read(Box b) {
        Object r = b.get();
        return r;
    }
}

class Box {
    Object v;

    Object w;

    Object get() {
        return v;
    }

    Object peek() {
        return w;
    }
}

class Base {
    Object field;

    Base(Object field) {
        this.field = field;
    }

    Object val() {
        return field;
    }
}

class Sub1 extends Base {
    Object other;

    Sub1(Object field, Object other) {
        super(field);
        this.other = other;
    }

    @Override
    Object val() {
        return other;
    }
}

class Sub2 extends Base {
    Sub2(Object field) {
        super(field);
    }

    @Override
    Object val() {
        Object fromSuper = super.val();
        return fromSuper;
    }
}

class Cell {
    Object v;

    Cell(Object v) {
        this.v = v;
    }

    Object get() {
        return v;
    }
}

class Plain {
    Object v;

    Plain(Object v) {
        this.v = v;
    }

    Object get() {
        return v;
    }
}

class Ent {
    GinA v;

    GinA get() {
        return v;
    }

    void go() {
        get().run();
    }
}

class Refl {
    Object v;

    Object get() {
        return v;
    }
}

class Ignored {
    Object v;

    Object get() {
        return v;
    }
}

class GinA implements Runnable {
    public void run() {
    }
}

class GinB implements Runnable {
    public void run() {
    }
}

class GinC implements Runnable {
    public void run() {
    }
}

class GinD implements Runnable {
    public void run() {
    }
}
