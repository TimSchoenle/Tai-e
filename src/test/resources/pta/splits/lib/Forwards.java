public class Forwards {

    private static Runs.Fn kept;

    /** Two methods that only hand on, before the one that runs it. */
    public static Object first(Runs.Fn fn) {
        if (fn == null) {
            return null;
        }
        java.util.Objects.requireNonNull(fn);
        Runs.Fn same = fn;
        return second(same);
    }

    private static Object second(Runs.Fn fn) {
        return Runs.apply(fn);
    }

    /** Back into the application. */
    public static Object through(Host host, Runs.Fn fn) {
        return host.run(fn);
    }

    public interface Host {
        Object run(Runs.Fn fn);
    }

    /** Keeps the function, so a later call may run it. */
    public static Object keep(Runs.Fn fn) {
        kept = fn;
        return fn.get();
    }

    public static Object again() {
        return kept.get();
    }

    /** Hands a function on that is captured by another one. */
    public static Object wrap(Runs.Fn fn) {
        return Runs.apply(() -> fn.get());
    }
}
