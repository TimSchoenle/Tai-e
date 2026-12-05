package joptsimple.internal;

import java.lang.reflect.Method;

/**
 * Stand-in of jopt-simple 5.0.4's class of this name, with a second
 * constructor (not in the real class) that only SecondCaller calls.
 */
class MethodInvokingValueConverter implements ValueConverter {

    private final Method method;

    private final Class<?> clazz;

    MethodInvokingValueConverter(Method method, Class<?> clazz) {
        this.method = method;
        this.clazz = clazz;
    }

    MethodInvokingValueConverter(Method other, int unused) throws NoSuchMethodException {
        this(String.class.getMethod("valueOf", Object.class), String.class);
    }

    public Object convert(String value) {
        return clazz.cast(Reflection.invoke(method, value));
    }
}
