import sun.emrfix.CastOpener;

import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Constructor;
import java.util.Collections;

/**
 * Objects of a class whose name is built at run time, cast to
 * java.util.Collections, whose only constructor is private (options
 * reflection-unresolved-cast-instances and reflection-encapsulated-methods):
 * no setAccessible that the analysis follows opens it.
 */
class CastHeld {

    static Object sink;

    public static void main(String[] args) throws Exception {
        sink = openedElsewhere(args[0]);
    }

    static Collections openedElsewhere(String suffix) throws Exception {
        Constructor<?> constructor = CastOpener.unknown(suffix).getDeclaredConstructor();
        open(constructor);
        return (Collections) constructor.newInstance();
    }

    static void open(AccessibleObject object) {
        object.setAccessible(true);
    }
}
