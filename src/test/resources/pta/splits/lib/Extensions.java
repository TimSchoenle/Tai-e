import java.util.Collections;
import java.util.HashMap;
import java.util.Map;

/**
 * Keeps values by name in a map that its constructor makes, and shows the map
 * as a view that cannot be changed.
 */
public class Extensions {

    private final Map<String, Object> values;

    public Extensions() {
        values = new HashMap<>();
    }

    public void add(String name, Object value) {
        values.put(name, value);
    }

    public Map<String, Object> view() {
        return Collections.unmodifiableMap(values);
    }

    /**
     * Answers from the map it was given, as a class loader can do.
     */
    public static class Loader {

        private final Map<String, Object> loaded;

        public Loader(Map<String, Object> loaded) {
            this.loaded = loaded;
        }

        public Object load(String name) {
            Object found = null;
            if (loaded != null) {
                found = loaded.get(name);
            }
            return found == null ? name : found;
        }
    }
}
