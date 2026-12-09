/**
 * Runs DmhReflective in a world where a class outside the JDK names
 * DirectMethodHandle in a string constant: option
 * reflection-dmh-no-reflective stands down.
 */
public class DmhStandDown {

    public static void main(String[] args) throws Exception {
        DmhReflective.main(args);
    }

    static Class<?> named() throws Exception {
        return Class.forName("java.lang.invoke.DirectMethodHandle$Holder");
    }
}
