package com.google.common.reflect;

import com.google.common.collect.ImmutableMap;

import java.lang.reflect.Method;

/**
 * Stand-in of Guava 33.6.0's class of this name: its handler of type
 * variables as Guava's bytecode has it, and an entry for the tests.
 */
public final class Types {

    private Types() {
    }

    public static Object callGetName() throws Throwable {
        return new TypeVariableInvocationHandler(new TypeVariableImpl())
                .invoke(null, TypeVariableImpl.class.getMethod("getName"), new Object[0]);
    }

    static final class TypeVariableImpl {

        public String getName() {
            return "T";
        }

        public String getTypeName() {
            return "T";
        }
    }

    static final class TypeVariableInvocationHandler {

        private static final ImmutableMap<String, Method> typeVariableMethods;

        static {
            ImmutableMap.Builder<String, Method> builder = ImmutableMap.builder();
            for (Method method : TypeVariableImpl.class.getMethods()) {
                if (method.getDeclaringClass().equals(TypeVariableImpl.class)) {
                    try {
                        method.setAccessible(true);
                    } catch (RuntimeException e) {
                        if (!e.getClass().getName().equals("java.security.AccessControlException")) {
                            throw e;
                        }
                    }
                    builder.put(method.getName(), method);
                }
            }
            typeVariableMethods = builder.buildKeepingLast();
        }

        private final TypeVariableImpl typeVariableImpl;

        TypeVariableInvocationHandler(TypeVariableImpl typeVariableImpl) {
            this.typeVariableImpl = typeVariableImpl;
        }

        public Object invoke(Object proxy, Method method, Object[] args) throws Throwable {
            String methodName = method.getName();
            Method typeVariableMethod = typeVariableMethods.get(methodName);
            if (typeVariableMethod == null) {
                throw new UnsupportedOperationException(methodName);
            }
            return typeVariableMethod.invoke(typeVariableImpl, args);
        }
    }
}
