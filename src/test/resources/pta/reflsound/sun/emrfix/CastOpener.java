package sun.emrfix;

import java.lang.reflect.Constructor;
import java.util.Collections;

/**
 * A world class in a JDK package name that makes an object of a class whose
 * name is built at run time; its setAccessible counts as one of the JDK.
 */
public class CastOpener {

    public static Class<?> unknown(String suffix) throws Exception {
        return Class.forName(new StringBuilder().append("java.util.").append(suffix).toString());
    }

    public static Collections openedByTheJdk(String suffix) throws Exception {
        Constructor<?> constructor = unknown(suffix).getDeclaredConstructor();
        constructor.setAccessible(true);
        return (Collections) constructor.newInstance();
    }
}
