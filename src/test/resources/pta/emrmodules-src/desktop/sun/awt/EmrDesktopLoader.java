package sun.awt;

import java.lang.reflect.Method;

/**
 * Option reflection-openers-module-precise (s120 fx59): a class of
 * java.desktop that subclasses the public java.base class ClassLoader makes
 * its protected static registerAsParallelCapable() accessible, which
 * checkCanSetAccessible lets it do (protected static member of a public
 * class in an exported package, caller a subclass) although java.base opens
 * java.lang to no module. The Method is invoked by EmrProtected, which has
 * no language access to it, so the call needs the open.
 */
public class EmrDesktopLoader extends ClassLoader {
    public static Method open() throws Exception {
        Method register = ClassLoader.class.getDeclaredMethod("registerAsParallelCapable");
        register.setAccessible(true);
        return register;
    }
}
