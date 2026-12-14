/**
 * Option reflection-openers-module-precise (s120 fx59): invokes the
 * protected static ClassLoader.registerAsParallelCapable() that the
 * java.desktop subclass EmrDesktopLoader made accessible (compiled with the
 * java.desktop javac run of EmrModules.java).
 */
public class EmrProtected {
    public static void main(String[] args) throws Exception {
        sun.awt.EmrDesktopLoader.open().invoke(null);
    }
}
