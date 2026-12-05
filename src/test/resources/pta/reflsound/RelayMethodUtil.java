import java.lang.reflect.Method;
import java.security.AccessController;
import java.security.PrivilegedActionException;
import java.security.PrivilegedExceptionAction;

/**
 * The shape of the JDK's sun.reflect.misc.MethodUtil (its field bounce and
 * how it is looked up), for the shape reader in a world without the JDK
 * class's own trampoline; the nested classes have other shapes.
 */
public class RelayMethodUtil {

    public static void main(String[] args) throws Exception {
        Util.invoke(RelayMethodUtil.class.getMethod("work"), null, new Object[0]);
    }

    public static void work() {
    }

    static final class Trampoline {

        private static Object invoke(Method m, Object obj, Object[] params) throws Exception {
            return m.invoke(obj, params);
        }
    }

    @SuppressWarnings("removal")
    public static final class Util {

        private static final Method bounce = getTrampoline();

        public static Object invoke(Method m, Object obj, Object[] params) throws Exception {
            return bounce.invoke(null, new Object[]{m, obj, params});
        }

        private static Method getTrampoline() {
            try {
                return AccessController.doPrivileged(
                        new PrivilegedExceptionAction<Method>() {
                            public Method run() throws Exception {
                                Class<?> t = getTrampolineClass();
                                Class<?>[] types = {Method.class, Object.class, Object[].class};
                                Method b = t.getDeclaredMethod("invoke", types);
                                b.setAccessible(true);
                                return b;
                            }
                        });
            } catch (PrivilegedActionException e) {
                throw new InternalError("bouncer cannot be found", e);
            }
        }

        private static Class<?> getTrampolineClass() {
            try {
                return Class.forName("RelayMethodUtil$Trampoline", true, Util.class.getClassLoader());
            } catch (ClassNotFoundException e) {
            }
            return null;
        }
    }

    /**
     * Its trampoline class is looked up by a name that is not constant.
     */
    @SuppressWarnings("removal")
    public static final class UtilNamed {

        private static final Method bounce = getTrampoline();

        static String name = "RelayMethodUtil$Trampoline";

        public static Object invoke(Method m, Object obj, Object[] params) throws Exception {
            return bounce.invoke(null, new Object[]{m, obj, params});
        }

        private static Method getTrampoline() {
            try {
                return AccessController.doPrivileged(
                        new PrivilegedExceptionAction<Method>() {
                            public Method run() throws Exception {
                                return getTrampolineClass().getDeclaredMethod("invoke",
                                        Method.class, Object.class, Object[].class);
                            }
                        });
            } catch (PrivilegedActionException e) {
                throw new InternalError(e);
            }
        }

        private static Class<?> getTrampolineClass() throws ClassNotFoundException {
            return Class.forName(name, true, UtilNamed.class.getClassLoader());
        }
    }
}
