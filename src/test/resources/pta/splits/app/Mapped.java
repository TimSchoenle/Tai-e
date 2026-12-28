import java.util.HashMap;
import java.util.Map;
import java.util.function.Function;

/** One call of computeIfAbsent that runs a map of the JDK, one of the application and one of a library. */
class Mapped {
    static class A { }
    static class B { }

    static class Own extends HashMap<Object, Object> {
        final HashMap<Object, Object> inner = new HashMap<>();

        @Override
        public Object computeIfAbsent(Object key, Function<? super Object, ? extends Object> f) {
            return inner.computeIfAbsent(key, f);
        }
    }

    static <T> T pass(T object) {
        Object[] held = {object};
        @SuppressWarnings("unchecked")
        T same = (T) held[0];
        return same;
    }

    static Object ask(Map<Object, Object> map, Function<Object, Object> f) {
        return map.computeIfAbsent("k", f);
    }

    public static void main(String[] args) {
        ask(pass(new Own()), k -> new A()).hashCode();
        ask(pass(pass(pass(new HashMap<>()))), k -> new B()).hashCode();
        ask(pass(pass(new LibMap())), k -> new B()).hashCode();
        Map<Object, Object> any = args.length > 0 ? pass(new Own())
                : args.length > 1 ? pass(pass(new HashMap<>())) : pass(pass(pass(new LibMap())));
        any.computeIfAbsent("m", k -> new A()).hashCode();
    }
}
