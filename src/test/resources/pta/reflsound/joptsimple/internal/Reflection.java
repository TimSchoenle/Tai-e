package joptsimple.internal;

import java.lang.reflect.Method;

/**
 * Stand-in of jopt-simple 5.0.4's class of this name: the parts that the
 * relay rule reads (findConverter is reduced to the valueOf path).
 */
public final class Reflection {

    private Reflection() {
    }

    public static ValueConverter findConverter(Class<?> clazz) {
        return valueOfConverter(clazz);
    }

    private static ValueConverter valueOfConverter(Class<?> clazz) {
        try {
            Method valueOf = clazz.getMethod("valueOf", String.class);
            return new MethodInvokingValueConverter(valueOf, clazz);
        } catch (NoSuchMethodException ignored) {
            return null;
        }
    }

    public static Object invoke(Method method, Object... args) {
        try {
            return method.invoke(null, args);
        } catch (Exception ex) {
            throw new IllegalStateException(ex);
        }
    }
}
