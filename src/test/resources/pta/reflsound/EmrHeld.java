import java.lang.reflect.Method;
import java.util.concurrent.ForkJoinTask;

/**
 * The protected static ForkJoinTask.peekNextLocalTask, invoked by a
 * stranger and never made accessible: held.
 */
public class EmrHeld {

    public static void main(String[] args) throws Exception {
        Method peek = ForkJoinTask.class.getDeclaredMethod("peekNextLocalTask");
        EmrStranger.call(peek);
    }
}
