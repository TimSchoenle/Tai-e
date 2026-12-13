import java.lang.reflect.Method;
import java.util.concurrent.atomic.AtomicReferenceFieldUpdater;

/**
 * Calls the JDK's sun.reflect.misc.MethodUtil#invoke reflectively (the
 * package is not exported) with Methods of sun.misc.Unsafe,
 * jdk.internal.misc.Unsafe and AtomicReferenceFieldUpdater (static
 * getUnsafe(), newUpdater, and get on an updater object, which dispatches to
 * AtomicReferenceFieldUpdaterImpl), and with Object.toString on the updater
 * and work(). With option premise-trampoline-no-unsafe the trampoline calls
 * only toString and work.
 */
public class TrampolineUnsafe {

    volatile Object f;

    static Method util;

    public static void main(String[] args) throws Exception {
        util = Class.forName("sun.reflect.misc.MethodUtil")
                .getMethod("invoke", Method.class, Object.class, Object[].class);
        AtomicReferenceFieldUpdater<TrampolineUnsafe, Object> updater =
                AtomicReferenceFieldUpdater.newUpdater(TrampolineUnsafe.class, Object.class, "f");
        bounce(sun.misc.Unsafe.class.getMethod("getUnsafe"), null);
        bounce(Class.forName("jdk.internal.misc.Unsafe").getMethod("getUnsafe"), null);
        bounce(AtomicReferenceFieldUpdater.class.getMethod("newUpdater", Class.class, Class.class, String.class), null);
        bounce(AtomicReferenceFieldUpdater.class.getMethod("get", Object.class), updater);
        bounce(Object.class.getMethod("toString"), updater);
        bounce(TrampolineUnsafe.class.getMethod("work"), null);
    }

    static void bounce(Method m, Object receiver) throws Exception {
        util.invoke(null, new Object[]{m, receiver, new Object[]{new TrampolineUnsafe()}});
    }

    public static void work() {
    }
}
