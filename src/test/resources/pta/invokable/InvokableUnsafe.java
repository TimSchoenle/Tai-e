import com.google.common.reflect.Invokable;

import java.lang.reflect.Method;
import java.util.concurrent.atomic.AtomicReferenceFieldUpdater;

/**
 * Calls Guava's Invokable#invoke (stand-in) with Methods of sun.misc.Unsafe,
 * jdk.internal.misc.Unsafe and AtomicReferenceFieldUpdater (static
 * getUnsafe(), newUpdater, and get on an updater object, which dispatches to
 * AtomicReferenceFieldUpdaterImpl), and with Object.toString on the updater
 * and work(). With option premise-invokable-no-unsafe the Method.invoke of
 * MethodInvokable#invokeInternal calls only toString and work. Its own
 * Method.invoke in relay() calls all of them with the option on or off.
 */
public class InvokableUnsafe {

    volatile Object f;

    public static void main(String[] args) throws Exception {
        AtomicReferenceFieldUpdater<InvokableUnsafe, Object> updater =
                AtomicReferenceFieldUpdater.newUpdater(InvokableUnsafe.class, Object.class, "f");
        call(sun.misc.Unsafe.class.getMethod("getUnsafe"), null);
        call(Class.forName("jdk.internal.misc.Unsafe").getMethod("getUnsafe"), null);
        call(AtomicReferenceFieldUpdater.class.getMethod("newUpdater", Class.class, Class.class, String.class), null);
        call(AtomicReferenceFieldUpdater.class.getMethod("get", Object.class), updater);
        call(Object.class.getMethod("toString"), updater);
        call(InvokableUnsafe.class.getMethod("work"), null);
    }

    @SuppressWarnings("unchecked")
    static void call(Method m, Object receiver) throws Exception {
        ((Invokable<Object, Object>) (Invokable<?, ?>) Invokable.from(m)).invoke(receiver, new InvokableUnsafe());
        relay(m, receiver);
    }

    static void relay(Method m, Object receiver) throws Exception {
        m.invoke(receiver, new Object[]{new InvokableUnsafe()});
    }

    public static void work() {
    }

    /**
     * Not MethodInvokable's shape: it has field method, but its one
     * Method.invoke is on an element of its parameter args.
     */
    static final class OtherShape {

        final Method method;

        OtherShape(Method method) {
            this.method = method;
        }

        Object invokeInternal(Object receiver, Object[] args) throws Exception {
            return ((Method) args[0]).invoke(receiver, args);
        }
    }
}
