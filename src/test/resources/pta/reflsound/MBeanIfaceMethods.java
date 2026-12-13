import java.lang.reflect.Method;

/**
 * Passes Methods through one helper to the JDK's
 * com.sun.jmx.mbeanserver.StandardMBeanIntrospector#invokeM2(Method, ..)
 * and ConvertingMethod.from(Method) (reflective calls; the package is not
 * exported). Three denote public methods declared by an interface
 * (Runnable.run, Api.ping, the static Api.make); three do not (the private
 * Api.hidden, Object.toString, work). With option
 * reflection-mbean-interface-methods only the first three reach invokeM2's
 * Method parameter and ConvertingMethod's method field.
 */
public class MBeanIfaceMethods {

    public interface Api {

        void ping();

        static void make() {
        }

        private void hidden() {
        }

        default void use() {
            hidden();
        }
    }

    static Method invokeM2;

    static Method from;

    static Object introspector;

    public static void main(String[] args) throws Exception {
        Class<?> standard = Class.forName("com.sun.jmx.mbeanserver.StandardMBeanIntrospector");
        Method getInstance = standard.getDeclaredMethod("getInstance");
        getInstance.setAccessible(true);
        introspector = getInstance.invoke(null);
        invokeM2 = standard.getDeclaredMethod("invokeM2",
                Method.class, Object.class, Object[].class, Object.class);
        invokeM2.setAccessible(true);
        from = Class.forName("com.sun.jmx.mbeanserver.ConvertingMethod")
                .getDeclaredMethod("from", Method.class);
        from.setAccessible(true);
        pass(Runnable.class.getMethod("run"));
        pass(Api.class.getMethod("ping"));
        pass(Api.class.getMethod("make"));
        pass(Api.class.getDeclaredMethod("hidden"));
        pass(Object.class.getMethod("toString"));
        pass(MBeanIfaceMethods.class.getMethod("work"));
    }

    static void pass(Method m) throws Exception {
        invokeM2.invoke(introspector, m, null, new Object[0], null);
        from.invoke(null, m);
    }

    public static void work() {
    }
}
