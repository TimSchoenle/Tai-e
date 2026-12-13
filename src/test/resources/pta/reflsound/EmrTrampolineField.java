import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Field;
import java.lang.reflect.Method;

/**
 * The trampoline calls setAccessible on the Field object of
 * Thread.parkBlocker: it opens nothing, so the later Field.set waits.
 */
public class EmrTrampolineField {

    public static void main(String[] args) throws Exception {
        Field blocker = Thread.class.getDeclaredField("parkBlocker");
        Method setAccessible = AccessibleObject.class.getMethod("setAccessible", boolean.class);
        Class<?> util = Class.forName("sun.reflect.misc.MethodUtil");
        Method invoke = util.getMethod("invoke", Method.class, Object.class, Object[].class);
        invoke.invoke(null, new Object[]{setAccessible, blocker, new Object[]{Boolean.TRUE}});
        blocker.set(Thread.currentThread(), new EmrBlocker());
    }
}

class EmrBlocker {
}
