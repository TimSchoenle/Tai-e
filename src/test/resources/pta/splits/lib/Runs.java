public class Runs {

    public interface Fn {
        Object get();
    }

    public interface Maker<F> {
        Box make(F from);
    }

    public interface Pick {
        Object pick(Object value);
    }

    public interface Run {
        Object run(Fn function);
    }

    public static Object again(Fn fn) {
        return fn.get();
    }

    public static Object last(Fn fn) {
        return fn.get();
    }

    public static Object pick(Pick pick) {
        return pick.pick(new Object());
    }

    public static Object run(Run run) {
        return run.run(Object::new);
    }

    /** Calls a maker of the application. */
    public static <F> Box make(Maker<F> maker, F from) {
        return maker.make(from);
    }

    /** A helper of the library: not split. */
    public static Object apply(Fn fn) {
        return fn.get();
    }
}
