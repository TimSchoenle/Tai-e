public class Runs {

    public interface Fn {
        Object get();
    }

    public interface Maker<F> {
        Box make(F from);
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
