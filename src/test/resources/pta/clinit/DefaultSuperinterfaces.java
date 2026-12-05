/**
 * Class initialization of superinterfaces. Each interface has a static field
 * whose initializer calls a method of Effects of its own; none is a constant.
 * The methods named neg* run in no JVM; early and alone run through a static
 * field read, so in every analysis.
 */
class DefaultSuperinterfaces {

    public static void main(String[] args) {
        new Direct();
        NoInitializer.touch();
        new Own();
        new ViaPlain();
        new Child();
        new PrivateImpl();
        new CycleImpl();
        // the interface is initialized before a class implements it
        Object early = Early.X;
        new EarlyImpl();
        Object alone = Alone.X;
        new Negative();
        Fun fun = () -> null;
        Object marked = (Plain & MarkerDefault) () -> null;
        Plain plain = () -> null;
    }
}

class Effects {

    static Object last;

    static Object sink(Object o) {
        last = o;
        return o;
    }

    static Object direct() {
        return sink(new Object());
    }

    static Object noInitializer() {
        return sink(new Object());
    }

    static Object own() {
        return sink(new Object());
    }

    static Object base() {
        return sink(new Object());
    }

    static Object parent() {
        return sink(new Object());
    }

    static Object privateMethod() {
        return sink(new Object());
    }

    static Object cycle() {
        return sink(new CycleImpl());
    }

    static Object early() {
        return sink(new Object());
    }

    static Object earlyBase() {
        return sink(new Object());
    }

    static Object alone() {
        return sink(new Object());
    }

    static Object negAloneBase() {
        return sink(new Object());
    }

    static Object lambda() {
        return sink(new Object());
    }

    static Object marker() {
        return sink(new Object());
    }

    static Object negAbstract() {
        return sink(new Object());
    }

    static Object negStatic() {
        return sink(new Object());
    }

    static Object negMiddle() {
        return sink(new Object());
    }

    static Object negPlain() {
        return sink(new Object());
    }
}

interface DirectDefault {
    Object X = Effects.direct();

    default void m() {
    }
}

class Direct implements DirectDefault {
}

interface NoInitializerDefault {
    Object X = Effects.noInitializer();

    default void m() {
    }
}

/** Initialized by a static call; has no initializer of its own. */
class NoInitializer implements NoInitializerDefault {
    static void touch() {
    }
}

interface OwnDefault {
    Object X = Effects.own();

    default void m() {
    }
}

class Own implements OwnDefault {
    static Object y = Effects.sink(new Object());
}

interface BaseDefault {
    Object X = Effects.base();

    default void m() {
    }
}

/** Declares no default method: not initialized, but passed through. */
interface Middle extends BaseDefault {
    Object X = Effects.negMiddle();
}

class ViaPlain implements Middle {
}

interface ParentDefault {
    Object X = Effects.parent();

    default void m() {
    }
}

class Parent implements ParentDefault {
}

class Child extends Parent {
}

interface PrivateOnly {
    Object X = Effects.privateMethod();

    private void m() {
    }
}

class PrivateImpl implements PrivateOnly {
}

interface CycleDefault {
    Object X = Effects.cycle();

    default void m() {
    }
}

class CycleImpl implements CycleDefault {
}

interface EarlyBase {
    Object Y = Effects.earlyBase();

    default void m() {
    }
}

interface Early extends EarlyBase {
    Object X = Effects.early();
}

class EarlyImpl implements Early {
}

interface AloneBase {
    Object Y = Effects.negAloneBase();

    default void m() {
    }
}

/** Initialized, but implemented by no class. */
interface Alone extends AloneBase {
    Object X = Effects.alone();
}

interface AbstractOnly {
    Object X = Effects.negAbstract();

    void m();
}

interface StaticOnly {
    Object X = Effects.negStatic();

    static void m() {
    }
}

class Negative implements AbstractOnly, StaticOnly {
    @Override
    public void m() {
    }
}

interface Fun {
    Object X = Effects.lambda();

    Object get();

    default void m() {
    }
}

interface MarkerDefault {
    Object X = Effects.marker();

    default void mark() {
    }
}

interface Plain {
    Object X = Effects.negPlain();

    Object get();
}
