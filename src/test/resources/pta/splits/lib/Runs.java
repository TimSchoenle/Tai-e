public class Runs {

    public interface Fn {
        Object get();
    }

    /** A helper of the library: not split. */
    public static Object apply(Fn fn) {
        return fn.get();
    }
}
