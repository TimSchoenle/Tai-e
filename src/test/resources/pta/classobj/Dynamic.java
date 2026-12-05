import java.util.Set;
import java.util.TreeSet;

/**
 * An invokedynamic site, of a record, that gets a call of an API of classes
 * (test ClassObjTest).
 */
public class Dynamic {

    public static final Set<String> SEEN = new TreeSet<>();

    public static void hit(String name) {
        SEEN.add(name);
    }

    public static void main(String[] args) {
        if (new Value("text").toString().contains("text")) {
            hit("record");
        }
    }

    record Value(String text) {
    }
}
