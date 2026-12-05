import com.google.common.collect.ImmutableMap;
import com.google.common.reflect.Types;

import java.lang.reflect.Method;

/**
 * Uses the stand-in of Guava's Types$TypeVariableInvocationHandler (in this
 * directory) and fills another ImmutableMap with another Method object: the
 * analysis merges the values of the maps, as it does for the real class. The
 * nested classes have other shapes.
 */
public class RelayGuava {

    public static void main(String[] args) throws Throwable {
        Types.callGetName();
        ImmutableMap.<String, Method>builder()
                .put("leak", RelayGuava.class.getMethod("leak"))
                .buildKeepingLast();
    }

    public static void leak() {
    }

    public static final class Impl {

        public String getName() {
            return "T";
        }
    }

    /**
     * Its map gets a value that is not from getMethods().
     */
    static final class HandlerOther {

        private static final ImmutableMap<String, Method> typeVariableMethods;

        static {
            ImmutableMap.Builder<String, Method> builder = ImmutableMap.builder();
            builder.put("x", Impl.class.getDeclaredMethods()[0]);
            typeVariableMethods = builder.buildKeepingLast();
        }

        public Object invoke(Object proxy, Method method, Object[] args) throws Throwable {
            Method m = typeVariableMethods.get(method.getName());
            return m.invoke(null, args);
        }
    }

    /**
     * Its builder gets values from getMethods() and escapes to another method
     * too, which could put any Method object.
     */
    static final class HandlerEscapeFilled {

        private static final ImmutableMap<String, Method> typeVariableMethods;

        static {
            ImmutableMap.Builder<String, Method> builder = ImmutableMap.builder();
            for (Method method : Impl.class.getMethods()) {
                builder.put(method.getName(), method);
            }
            fill(builder);
            typeVariableMethods = builder.buildKeepingLast();
        }

        static void fill(ImmutableMap.Builder<String, Method> builder) {
        }

        public Object invoke(Object proxy, Method method, Object[] args) throws Throwable {
            Method m = typeVariableMethods.get(method.getName());
            return m.invoke(null, args);
        }
    }

    /**
     * Its builder escapes to another method.
     */
    static final class HandlerEscape {

        private static final ImmutableMap<String, Method> typeVariableMethods;

        static {
            ImmutableMap.Builder<String, Method> builder = ImmutableMap.builder();
            fill(builder);
            typeVariableMethods = builder.buildKeepingLast();
        }

        static void fill(ImmutableMap.Builder<String, Method> builder) {
        }

        public Object invoke(Object proxy, Method method, Object[] args) throws Throwable {
            Method m = typeVariableMethods.get(method.getName());
            return m.invoke(null, args);
        }
    }

    /**
     * Its map field is written outside of the class initializer too.
     */
    static final class HandlerWritten {

        private static ImmutableMap<String, Method> typeVariableMethods;

        static {
            ImmutableMap.Builder<String, Method> builder = ImmutableMap.builder();
            for (Method method : Impl.class.getMethods()) {
                builder.put(method.getName(), method);
            }
            typeVariableMethods = builder.buildKeepingLast();
        }

        static void reset() {
            typeVariableMethods = ImmutableMap.<String, Method>builder().buildKeepingLast();
        }

        public Object invoke(Object proxy, Method method, Object[] args) throws Throwable {
            Method m = typeVariableMethods.get(method.getName());
            return m.invoke(null, args);
        }
    }
}
