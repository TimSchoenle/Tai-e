/**
 * Option reflection-openers-module-precise (s120 fx59): the main class that
 * runs an opener of java.desktop (EmrBase.java runs one of java.base). The
 * class files of ../emrmodules are compiled from the sources of this
 * directory with the javac of JDK 17 (the tests' JDK), in this directory, one
 * patched module per javac run:
 * <pre>
 * javac --patch-module java.desktop=desktop
 *   --add-exports java.desktop/sun.awt=ALL-UNNAMED -d ../emrmodules
 *   EmrModules.java EmrProtected.java desktop/sun/awt/EmrDesktopOpener.java
 *   desktop/sun/awt/EmrDesktopLoader.java
 * javac --patch-module java.base=base
 *   --add-exports java.base/sun.nio.ch=ALL-UNNAMED -d ../emrmodules
 *   EmrBase.java base/sun/nio/ch/EmrBaseOpener.java
 * </pre>
 */
public class EmrModules {
    public static void main(String[] args) throws Exception {
        sun.awt.EmrDesktopOpener.run();
    }
}
