package sun.dmhfix;

/**
 * A world class in a JDK package name that names DirectMethodHandle: the
 * stand-down check of option reflection-dmh-no-reflective reads it.
 */
public class DmhSunNamed {

    static Class<?> named() throws Exception {
        return Class.forName("java.lang.invoke.DirectMethodHandle");
    }
}
