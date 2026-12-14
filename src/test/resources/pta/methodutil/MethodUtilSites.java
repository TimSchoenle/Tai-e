import java.lang.reflect.Method;

import sun.reflect.misc.MethodUtil;

/**
 * Fixture of option method-util-site-contexts: two direct calls of the JDK's
 * sun.reflect.misc.MethodUtil#invoke, each with its own static method and its
 * own argument, a third with an instance method, and a reflective call of
 * MethodUtil#invoke itself.
 */
public class MethodUtilSites {

    public static void main(String[] args) throws Exception {
        Object first = MethodUtil.invoke(
                MethodUtilSites.class.getMethod("first", Object.class), null, new Object[]{new FirstArg()});
        sinkFirst(first);
        Object second = MethodUtil.invoke(
                MethodUtilSites.class.getMethod("second", Object.class), null, new Object[]{new SecondArg()});
        sinkSecond(second);
        MethodUtil.invoke(Receiver.class.getMethod("third", Object.class), new Receiver(),
                new Object[]{new ThirdArg()});
        Method invoke = MethodUtil.class.getMethod("invoke", Method.class, Object.class, Object[].class);
        invoke.invoke(null, new Object[]{
                MethodUtilSites.class.getMethod("reflective", Object.class), null, new Object[]{new ReflArg()}});
    }

    public static Object first(Object o) {
        return o;
    }

    public static Object second(Object o) {
        return o;
    }

    public static void reflective(Object o) {
    }

    static void sinkFirst(Object o) {
    }

    static void sinkSecond(Object o) {
    }

    public static class Receiver {
        public void third(Object o) {
        }
    }

    static class FirstArg {
    }

    static class SecondArg {
    }

    static class ThirdArg {
    }

    static class ReflArg {
    }
}
