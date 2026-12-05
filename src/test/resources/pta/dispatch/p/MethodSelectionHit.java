package p;

import java.util.Set;
import java.util.TreeSet;

/**
 * Records names for classes of named packages, which cannot use MethodSelection.
 */
public class MethodSelectionHit {

    public static final Set<String> SEEN = new TreeSet<>();

    public static void hit(String name) {
        SEEN.add(name);
    }
}
