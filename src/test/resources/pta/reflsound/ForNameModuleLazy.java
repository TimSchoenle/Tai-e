/**
 * Class.forName of a name that is no string constant, with Solar: every
 * overload answers an unknown class object, and the cast of the new
 * instance infers the class.
 */
public class ForNameModuleLazy {

    public static void main(String[] args) throws Exception {
        String name = new String("FmLazy");
        Class<?> byName = Class.forName(name);
        PTAAssert.sizeEquals(1, byName);
        Class<?> byModule = Class.forName(ForNameModuleLazy.class.getModule(), name);
        Object o = byModule.newInstance();
        PTAAssert.calls("<FmLazy: void <init>()>");
        FmLazy lazy = (FmLazy) o;
        PTAAssert.hasInstanceOf(lazy, "FmLazy");
    }
}

class FmLazy {
}
