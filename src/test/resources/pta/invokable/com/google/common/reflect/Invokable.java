package com.google.common.reflect;

import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;

/**
 * Stand-in of Guava 33.6.0's class of this name: invoke, from, and
 * MethodInvokable#invokeInternal as Guava's bytecode has them (one
 * Method.invoke, on field method).
 */
public abstract class Invokable<T, R> {

    Invokable() {
    }

    public static Invokable<?, Object> from(Method method) {
        return new MethodInvokable<>(method);
    }

    @SuppressWarnings("unchecked")
    public final R invoke(T receiver, Object... args) throws InvocationTargetException, IllegalAccessException {
        return (R) invokeInternal(receiver, args);
    }

    abstract Object invokeInternal(Object receiver, Object[] args)
            throws InvocationTargetException, IllegalAccessException;

    static class MethodInvokable<T> extends Invokable<T, Object> {

        final Method method;

        MethodInvokable(Method method) {
            this.method = method;
        }

        @Override
        final Object invokeInternal(Object receiver, Object[] args)
                throws InvocationTargetException, IllegalAccessException {
            return method.invoke(receiver, args);
        }
    }
}
