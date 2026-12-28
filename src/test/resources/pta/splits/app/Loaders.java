import java.util.Collections;
import java.util.HashMap;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

/**
 * A loader of the library answers from the map of one object of the library;
 * another map and another view hold other objects.
 */
class Loaders {

    static class A {
    }

    static class B {
    }

    static class Pad {
        Object note;

        void write(Object note) {
            this.note = note;
        }
    }

    /** An owner in the application, which the options need. */
    static class Desk {
        final Pad pad = new Pad();
    }

    /** What the calls of a real run gave back. */
    static final Set<String> SEEN = new TreeSet<>();

    public static void main(String[] args) {
        Extensions extensions = new Extensions();
        extensions.add("a", new A());
        Extensions.Loader loader = new Extensions.Loader(extensions.view());

        Map<String, Object> others = new HashMap<>();
        others.put("b", new B());
        Object other = Collections.unmodifiableMap(others).get("b");
        SEEN.add("other " + other.getClass().getName());
        other.hashCode();

        Object known = loader.load("a");
        SEEN.add("loader " + known.getClass().getName());
        known.hashCode();
        Object unknown = loader.load("b");
        SEEN.add("loader " + unknown.getClass().getName());

        new Desk().pad.write(other);
    }
}
