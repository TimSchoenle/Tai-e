package com.sun.jna;

import java.lang.reflect.Method;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Iterator;
import java.util.Set;

/**
 * Stand-in of JNA 5.17.0's class of this name: the parts that the relay rule
 * reads, as JNA's source has them, and two accessors for the tests.
 */
public class CallbackReference {

    private final Callback callback;

    private final DefaultCallbackProxy proxy;

    public CallbackReference(Callback callback) {
        this.callback = callback;
        this.proxy = new DefaultCallbackProxy(getCallbackMethod(callback));
    }

    public Object proxy() {
        return proxy;
    }

    public Object call(Object[] args) {
        return proxy.callback(args);
    }

    static Class<?> findCallbackClass(Class<?> type) {
        if (!Callback.class.isAssignableFrom(type)) {
            throw new IllegalArgumentException(message(type.getName(), " is not derived from com.sun.jna.Callback"));
        }
        if (type.isInterface()) {
            return type;
        }
        Class<?>[] ifaces = type.getInterfaces();
        for (int i = 0; i < ifaces.length; i++) {
            if (Callback.class.isAssignableFrom(ifaces[i])) {
                return ifaces[i];
            }
        }
        if (Callback.class.isAssignableFrom(type.getSuperclass())) {
            return findCallbackClass(type.getSuperclass());
        }
        return type;
    }

    private static Method getCallbackMethod(Callback callback) {
        return getCallbackMethod(findCallbackClass(callback.getClass()));
    }

    private static Method checkMethod(Method m) {
        if (m.getParameterTypes().length > 256) {
            throw new UnsupportedOperationException(message("Method signature exceeds the maximum parameter count: ", m));
        }
        return m;
    }

    /**
     * The one string concatenation of the fixture: the handler of the
     * concatenation names its variables by a counter in the order the
     * analysis reaches them, so concatenations in several methods would make
     * the variable names depend on the order.
     */
    private static String message(Object head, Object tail) {
        return head + "" + tail;
    }

    private static Method getCallbackMethod(Class<?> cls) {
        Method[] pubMethods = cls.getDeclaredMethods();
        Method[] classMethods = cls.getMethods();
        Set<Method> pmethods = new HashSet<Method>(Arrays.asList(pubMethods));
        pmethods.retainAll(Arrays.asList(classMethods));
        for (Iterator<Method> i = pmethods.iterator(); i.hasNext();) {
            Method m = i.next();
            if (Callback.FORBIDDEN_NAMES.contains(m.getName())) {
                i.remove();
            }
        }
        Method[] methods = pmethods.toArray(new Method[0]);
        if (methods.length == 1) {
            return checkMethod(methods[0]);
        }
        for (int i = 0; i < methods.length; i++) {
            Method m = methods[i];
            if ("callback".equals(m.getName())) {
                return checkMethod(m);
            }
        }
        throw new IllegalArgumentException("Callback must implement a single public method,"
                + " or one public method named 'callback'");
    }

    private class DefaultCallbackProxy {

        private final Method callbackMethod;

        public DefaultCallbackProxy(Method callbackMethod) {
            this.callbackMethod = callbackMethod;
        }

        public Callback getCallback() {
            return callback;
        }

        private Object invokeCallback(Object[] args) {
            try {
                return callbackMethod.invoke(getCallback(), args);
            } catch (Exception e) {
                return null;
            }
        }

        public Object callback(Object[] args) {
            return invokeCallback(args);
        }
    }
}
