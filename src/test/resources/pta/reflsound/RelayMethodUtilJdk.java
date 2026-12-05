import java.lang.reflect.Method;

/**
 * Calls the JDK's sun.reflect.misc.MethodUtil#invoke reflectively (the
 * package is not exported). MethodUtilPlugin lets the other Method object in
 * field pollution flow into MethodUtil's field bounce, as the analysis'
 * pollution does.
 */
public class RelayMethodUtilJdk {

    static Method pollution;

    public static void main(String[] args) throws Exception {
        pollution = RelayMethodUtilJdk.class.getMethod("leak", Method.class, Object.class, Object[].class);
        Class<?> util = Class.forName("sun.reflect.misc.MethodUtil");
        Method invoke = util.getMethod("invoke", Method.class, Object.class, Object[].class);
        invoke.invoke(null, new Object[]{RelayMethodUtilJdk.class.getMethod("work"), null, new Object[0]});
    }

    public static void leak(Method m, Object obj, Object[] params) {
    }

    public static void work() {
    }
}
