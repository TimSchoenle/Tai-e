import com.sun.jna.Callback;
import com.sun.jna.CallbackReference;

import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Set;

/**
 * Uses the stand-in of JNA's CallbackReference (in this directory). The
 * tests analyse it without the JDK, so the set that getCallbackMethod makes
 * stays empty; main writes the proxy's final field by reflection instead
 * (which S118-P3 rules out for the real library): once with the method JNA
 * would find, once with another Method object, which stands here for the
 * analysis' pollution. The nested classes have other shapes.
 */
public class RelayJna {

    public static void main(String[] args) throws Exception {
        CallbackReference reference = new CallbackReference(new Clicker());
        Field field = Class.forName("com.sun.jna.CallbackReference$DefaultCallbackProxy")
                .getDeclaredField("callbackMethod");
        field.setAccessible(true);
        field.set(reference.proxy(), Click.class.getMethod("click", int.class));
        field.set(reference.proxy(), RelayJna.class.getMethod("leak"));
        reference.call(new Object[]{1});
    }

    public static void leak() {
    }

    public interface Click extends Callback {
        void click(int x);
    }

    static final class Clicker implements Click {

        @Override
        public void click(int x) {
        }
    }

    /**
     * Its set gets an element added.
     */
    public static final class ReferenceAdding {

        static Class<?> findCallbackClass(Class<?> type) {
            return type;
        }

        private static Method getCallbackMethod(Callback callback) {
            return getCallbackMethod(findCallbackClass(callback.getClass()));
        }

        private static Method checkMethod(Method m) {
            return m;
        }

        private static Method getCallbackMethod(Class<?> cls) {
            Set<Method> pmethods = new HashSet<Method>(Arrays.asList(cls.getDeclaredMethods()));
            pmethods.add(RelayJna.class.getDeclaredMethods()[0]);
            Method[] methods = pmethods.toArray(new Method[0]);
            return checkMethod(methods[0]);
        }

        private final class DefaultCallbackProxy {

            private final Method callbackMethod;

            DefaultCallbackProxy(Method callbackMethod) {
                this.callbackMethod = callbackMethod;
            }

            private Object invokeCallback(Object[] args) throws Exception {
                return callbackMethod.invoke(null, args);
            }
        }

        DefaultCallbackProxy make(Callback callback) {
            return new DefaultCallbackProxy(getCallbackMethod(callback));
        }
    }

    /**
     * Its findCallbackClass may return any class.
     */
    public static final class ReferenceAnyClass {

        static Class<?> findCallbackClass(Class<?> type) {
            return Object.class;
        }

        private static Method getCallbackMethod(Callback callback) {
            return getCallbackMethod(findCallbackClass(callback.getClass()));
        }

        private static Method checkMethod(Method m) {
            return m;
        }

        private static Method getCallbackMethod(Class<?> cls) {
            Set<Method> pmethods = new HashSet<Method>(Arrays.asList(cls.getDeclaredMethods()));
            Method[] methods = pmethods.toArray(new Method[0]);
            return checkMethod(methods[0]);
        }

        private final class DefaultCallbackProxy {

            private final Method callbackMethod;

            DefaultCallbackProxy(Method callbackMethod) {
                this.callbackMethod = callbackMethod;
            }

            private Object invokeCallback(Object[] args) throws Exception {
                return callbackMethod.invoke(null, args);
            }
        }

        DefaultCallbackProxy make(Callback callback) {
            return new DefaultCallbackProxy(getCallbackMethod(callback));
        }
    }

    /**
     * Its proxy can be constructed by any package.
     */
    public static final class ReferencePublic {

        static Class<?> findCallbackClass(Class<?> type) {
            return type;
        }

        private static Method getCallbackMethod(Callback callback) {
            return getCallbackMethod(findCallbackClass(callback.getClass()));
        }

        private static Method checkMethod(Method m) {
            return m;
        }

        private static Method getCallbackMethod(Class<?> cls) {
            Set<Method> pmethods = new HashSet<Method>(Arrays.asList(cls.getDeclaredMethods()));
            Method[] methods = pmethods.toArray(new Method[0]);
            return checkMethod(methods[0]);
        }

        public static final class DefaultCallbackProxy {

            private final Method callbackMethod;

            public DefaultCallbackProxy(Method callbackMethod) {
                this.callbackMethod = callbackMethod;
            }

            private Object invokeCallback(Object[] args) throws Exception {
                return callbackMethod.invoke(null, args);
            }
        }

        static DefaultCallbackProxy make(Callback callback) {
            return new DefaultCallbackProxy(getCallbackMethod(callback));
        }
    }
}
