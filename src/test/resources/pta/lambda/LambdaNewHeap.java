import java.util.ArrayList;
import java.util.List;
import java.util.function.Supplier;

/**
 * Option lambda-new-heap-context: a constructor reference makes its object at
 * the call of the functional method (in make, reached from two call sites);
 * with the caller's context the two calls make two context-sensitive objects,
 * with the selector's heap context as many as a plain new in make gives.
 */
public class LambdaNewHeap {

    static List<Object> first;

    static List<Object> second;

    static List<Object> plainFirst;

    static List<Object> plainSecond;

    public static void main(String[] args) {
        Supplier<List<Object>> maker = ArrayList::new;
        first = make(maker);
        second = make(maker);
        plainFirst = plain();
        plainSecond = plain();
    }

    static List<Object> make(Supplier<List<Object>> maker) {
        return maker.get();
    }

    static List<Object> plain() {
        return new ArrayList<>();
    }
}
