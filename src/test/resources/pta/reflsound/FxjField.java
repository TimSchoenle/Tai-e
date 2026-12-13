import com.sun.fxjdk.FxjOpener;

import java.lang.reflect.Field;

/**
 * setAccessible(true) on the package-private Thread.parkBlocker by a class
 * of the class path in a com.sun. package, then Field.set (s120 fx64).
 */
public class FxjField {

    public static void main(String[] args) throws Exception {
        Field blocker = Thread.class.getDeclaredField("parkBlocker");
        FxjOpener.open(blocker);
        blocker.set(Thread.currentThread(), new FxjBlocker());
    }
}

class FxjBlocker {
}
