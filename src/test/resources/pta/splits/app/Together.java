/** The other programs, and a maker that takes a function. */
class Together {

    /** Takes a function too. */
    static class Helper {
        Object run(Functions.Fn fn) {
            return fn.get();
        }
    }

    /** Lengthens the way of an object, so that it arrives later. */
    static <T> T pass(T object) {
        Object[] held = {object};
        @SuppressWarnings("unchecked")
        T same = (T) held[0];
        return same;
    }

    /**
     * Some calls of it have the context of a maker, and the one that the
     * library makes that of a method that takes a function. The first helper
     * runs before the library's call is found, the last one maybe after.
     */
    static Box made(Functions.Fn fn) {
        Box box = new Box();
        box.put(new Helper().run(fn));
        box.put(pass(new Helper()).run(fn));
        box.put(pass(pass(pass(pass(new Helper())))).run(fn));
        return box;
    }

    public static void main(String[] args) throws ClassNotFoundException {
        made(() -> new Functions.A()).get().hashCode();
        made(() -> new Functions.B()).get().hashCode();
        Runs.Maker<Functions.Fn> maker = Together::made;
        Runs.make(pass(pass(maker)), () -> new Functions.A()).get().hashCode();
        made(() -> new Owners.C()).get().hashCode();
        Functions.main(args);
        Owners.main(args);
        Throwables.main(args);
        CallerNames.main(args);
    }
}
