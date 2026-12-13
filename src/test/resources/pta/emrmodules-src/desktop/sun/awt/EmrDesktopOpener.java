package sun.awt;

import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.util.Collections;

/**
 * Option reflection-openers-module-precise (s120 fx59): a class of
 * java.desktop (package sun.awt) calls the private static
 * Collections.swap(Object[], int, int) of java.base by Method.invoke, and
 * writes the package-private Thread.parkBlocker by Field.set, each after its
 * own setAccessible. java.base opens java.util and java.lang to no module,
 * so checkCanSetAccessible refuses both. Compiled into the module with
 * --patch-module (see EmrModules).
 */
public class EmrDesktopOpener {
    public static void run() throws Exception {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        swap.setAccessible(true);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
        Field blocker = Thread.class.getDeclaredField("parkBlocker");
        blocker.setAccessible(true);
        blocker.set(Thread.currentThread(), new EmrDesktopOpener());
    }
}
