import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;

/**
 * Calls that reach two functions which give back their parameter, one of them
 * only for a {@code Map}: both pass the same argument to the same result,
 * under two filters.
 */
class LambdaIdentityFilters {

    static Object any(Object o) {
        return o;
    }

    static Map<Object, Object> map(Map<Object, Object> m) {
        return m;
    }

    @SuppressWarnings("unchecked")
    static <T, R> Function<Object, Object> loose(Function<T, R> f) {
        return (Function<Object, Object>) (Function<?, ?>) f;
    }

    public static void main(String[] args) {
        Object value = args.length == 0 ? new ArrayList<>() : new HashMap<>();
        boolean isMap = value instanceof Map;
        Function<Object, Object> narrowFirst = isMap
                ? loose(LambdaIdentityFilters::map) : loose(LambdaIdentityFilters::any);
        narrow(narrowFirst.apply(value));
        Function<Object, Object> wideFirst = isMap
                ? loose(LambdaIdentityFilters::any) : loose(LambdaIdentityFilters::any);
        if (isMap) {
            wideFirst = loose(LambdaIdentityFilters::map);
        }
        wide(wideFirst.apply(value));
    }

    static void narrow(Object o) {
        List.of(o);
    }

    static void wide(Object o) {
        List.of(o);
    }
}
