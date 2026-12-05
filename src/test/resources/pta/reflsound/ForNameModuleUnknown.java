/**
 * Class.forName of a name that is no string constant, with string-constant
 * inference: every overload answers the unknown class.
 */
public class ForNameModuleUnknown {

    public static void main(String[] args) throws Exception {
        String name = new String("FmUnknown");
        Class<?> byModule = Class.forName(ForNameModuleUnknown.class.getModule(), name);
        Class<?> byName = Class.forName(name);
        Class<?> byLoader = Class.forName(name, false, null);
        PTAAssert.sizeEquals(1, byModule, byName, byLoader);
    }
}

class FmUnknown {
    static Object mark = new Object();
}
