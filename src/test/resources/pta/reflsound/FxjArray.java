import com.sun.fxjdk.FxjOpener;

import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Method;
import java.util.Collections;

/**
 * AccessibleObject.setAccessible(AccessibleObject[], boolean) with the
 * private Collections.swap by a class of the class path in a com.sun.
 * package, then Method.invoke (s120 fx64).
 */
public class FxjArray {

    public static void main(String[] args) throws Exception {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        FxjOpener.openArray(new AccessibleObject[]{swap});
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
    }
}
