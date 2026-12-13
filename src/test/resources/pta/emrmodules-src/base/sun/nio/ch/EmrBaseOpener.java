package sun.nio.ch;

import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.util.Collections;

/**
 * Option reflection-openers-module-precise (s120 fx59): a class of java.base
 * (package sun.nio.ch) calls the private static Collections.swap(Object[],
 * int, int) by Method.invoke, and writes the package-private
 * Thread.parkBlocker by Field.set, each after its own setAccessible, which
 * checkCanSetAccessible lets a caller of java.base do. Compiled into the
 * module with --patch-module (see EmrModules).
 */
public class EmrBaseOpener {
    public static void run() throws Exception {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        swap.setAccessible(true);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
        Field blocker = Thread.class.getDeclaredField("parkBlocker");
        blocker.setAccessible(true);
        blocker.set(Thread.currentThread(), new EmrBaseOpener());
    }
}
