import java.util.HashMap;
import java.util.function.Function;

/** A map of a library that only hands the function on. */
public class LibMap extends HashMap<Object, Object> {
    public final HashMap<Object, Object> inner = new HashMap<>();

    @Override
    public Object computeIfAbsent(Object key, Function<? super Object, ? extends Object> f) {
        return inner.computeIfAbsent(key, f);
    }
}
