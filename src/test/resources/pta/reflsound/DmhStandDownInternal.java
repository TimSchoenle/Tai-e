/**
 * Runs DmhReflective in a world where a class outside the JDK names
 * DirectMethodHandle in internal form in a string constant: option
 * reflection-dmh-no-reflective stands down.
 */
public class DmhStandDownInternal {

    public static void main(String[] args) throws Exception {
        DmhReflective.main(args);
    }

    static String named() {
        return "java/lang/invoke/DirectMethodHandle";
    }
}
