package joptsimple.internal;

import java.lang.reflect.Method;

/**
 * A second caller in jopt's package (not in the real library): it passes
 * another Method object to a constructor call that the shape does not read.
 */
public final class SecondCaller {

    private SecondCaller() {
    }

    public static ValueConverter other(Method method) throws NoSuchMethodException {
        return new MethodInvokingValueConverter(method, 0);
    }
}
