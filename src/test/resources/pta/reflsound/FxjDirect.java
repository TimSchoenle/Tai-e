import com.sun.fxjdk.FxjOpener;

import java.lang.reflect.Method;
import java.util.Collections;

/**
 * setAccessible(true) on the private Collections.swap by a class of the
 * class path in a com.sun. package, then Method.invoke (s120 fx64).
 */
public class FxjDirect {

    public static void main(String[] args) throws Exception {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        FxjOpener.open(swap);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
    }
}
