/** A maker reached under one call site by the rule for makers and through the library. */
class Chain {

    static class Helper {
        Object run(Functions.Fn fn) {
            return fn.get();
        }
    }

    static <T> T pass(T object) {
        Object[] held = {object};
        @SuppressWarnings("unchecked")
        T same = (T) held[0];
        return same;
    }

    static Box made(Functions.Fn fn) {
        Box box = new Box();
        box.put(new Helper().run(fn));
        box.put(pass(new Helper()).run(fn));
        box.put(pass(pass(pass(pass(new Helper())))).run(fn));
        return box;
    }

    static Box outer(Functions.Fn fn) {
        Runs.Maker<Functions.Fn> maker = Chain::made;
        Runs.make(pass(pass(maker)), fn).get().hashCode();
        return made(fn);
    }

    public static void main(String[] args) {
        made(() -> new Functions.A()).get().hashCode();
        Runs.Maker<Functions.Fn> maker = Chain::outer;
        Runs.make(maker, () -> new Functions.A()).get().hashCode();
        Runs.make(maker, () -> new Functions.B()).get().hashCode();
    }
}
