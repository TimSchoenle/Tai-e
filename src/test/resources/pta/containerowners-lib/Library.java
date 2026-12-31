import java.util.ArrayList;
import java.util.List;

/**
 * A library with lists of its own and a helper that makes lists.
 */
public class Library {

    public static List<Object> newList() {
        return new ArrayList<>();
    }

    /**
     * Lists that libraries make and hand out: no helper that returns its own
     * allocation, so all of them stay one.
     */
    public final List<Object> handed = new ArrayList<>();

    public final Object lock = new Object();

    public static Object first(Object o) {
        List<Object> list = new ArrayList<>();
        list.add(o);
        return list.get(0);
    }

    /**
     * Nothing calls it.
     */
    public static List<Object> unused() {
        return new ArrayList<>();
    }

    public static Object second(Object o) {
        List<Object> list = new ArrayList<>();
        list.add(o);
        return list.get(0);
    }
}
