/**
 * Option reflection-openers-module-precise (s120 fx59): the main class that
 * runs an opener of java.base (compiled as EmrModules.java says).
 */
public class EmrBase {
    public static void main(String[] args) throws Exception {
        sun.nio.ch.EmrBaseOpener.run();
    }
}
