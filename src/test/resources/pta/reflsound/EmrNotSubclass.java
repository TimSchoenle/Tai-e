import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Method;
import java.util.concurrent.ForkJoinTask;

/**
 * A class that is no subclass of ForkJoinTask calls setAccessible on the
 * protected static peekNextLocalTask, alone and with an array:
 * checkCanSetAccessible lets neither open it, so the stranger's call stays
 * held.
 */
public class EmrNotSubclass {

    public static void main(String[] args) throws Exception {
        Method peek = ForkJoinTask.class.getDeclaredMethod("peekNextLocalTask");
        peek.setAccessible(true);
        AccessibleObject.setAccessible(new AccessibleObject[]{peek}, true);
        EmrStranger.call(peek);
    }
}
