package com.sun.fxjdk;

import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Field;
import java.lang.reflect.Method;

/**
 * A class of the class path in a com.sun. package (as com.sun.jna.* is):
 * an unnamed-module caller of setAccessible (s120 fx64).
 */
public class FxjOpener {

    public static void open(Method method) {
        method.setAccessible(true);
    }

    public static void open(Field field) {
        field.setAccessible(true);
    }

    public static void openArray(AccessibleObject[] members) {
        AccessibleObject.setAccessible(members, true);
    }

    public static void openReflectively(Method method) throws Exception {
        Method setAccessible = AccessibleObject.class.getMethod("setAccessible", boolean.class);
        setAccessible.invoke(method, new Object[]{Boolean.TRUE});
    }
}
