import java.lang.reflect.Method;
import java.util.Collections;
import java.util.HashMap;
import java.util.Map;

/**
 * Classes with the shape of ManagementFactoryHelper$LoggingMXBeanAccess
 * (ShapeMatch) and with one difference each.
 */
public class LoggingAccessShape {

    public static void main(String[] args) {
        new ShapeMatch().invoke("name");
        new ShapeTwoWriters().invoke("name");
        new ShapeNoWrapper().invoke("name");
        new ShapeTwoReaders().invoke("name");
        new ShapeNoConstant().invoke("name");
        new ShapeOtherMap().invoke("name");
        new ShapeRawReturn().invoke("name");
        new ShapeTwoInvokes().invoke("name");
        new ShapeWriterNotConstructor().invoke("name");
        new ShapeReaderElsewhere().invoke("name");
    }
}

/** The map that is wrapped is not the map that is filled. */
class ShapeOtherMap {

    final Object impl = new Object();

    final Map<String, Method> methods = initMethodMap(impl);

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        Class<?> intfClass = loadLoggingClass("ShapeBean");
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            methodsMap.putIfAbsent(m.getName(), m);
        }
        Map<String, Method> other = new HashMap<>();
        return Collections.unmodifiableMap(other);
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = methods.get(methodName);
        try {
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }
}

/** The filled map itself may be returned. */
class ShapeRawReturn {

    final Object impl = new Object();

    final Map<String, Method> methods = initMethodMap(impl);

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        Class<?> intfClass = loadLoggingClass("ShapeBean");
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            methodsMap.putIfAbsent(m.getName(), m);
        }
        Map<String, Method> wrapped = Collections.unmodifiableMap(methodsMap);
        if (impl == null) {
            return methodsMap;
        }
        return wrapped;
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = methods.get(methodName);
        try {
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }
}

/** The method that reads the field calls Method.invoke twice. */
class ShapeTwoInvokes {

    final Object impl = new Object();

    final Map<String, Method> methods = initMethodMap(impl);

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        Class<?> intfClass = loadLoggingClass("ShapeBean");
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            methodsMap.putIfAbsent(m.getName(), m);
        }
        return Collections.unmodifiableMap(methodsMap);
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = methods.get(methodName);
        try {
            if (args.length == 0) {
                @SuppressWarnings("unchecked")
                T none = (T) m.invoke(impl);
                return none;
            }
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }
}

interface ShapeBean {
    String name();

    void rename(String name);
}

class ShapeMatch {

    final Object impl = new Object();

    final Map<String, Method> methods = initMethodMap(impl);

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        if (impl == null) {
            return Collections.emptyMap();
        }
        Class<?> intfClass = loadLoggingClass("ShapeBean");
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            if (methodsMap.putIfAbsent(m.getName(), m) != null) {
                throw ShapeFailure.of(m.getName(), null);
            }
        }
        return Collections.unmodifiableMap(methodsMap);
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = methods.get(methodName);
        if (m == null) {
            throw new UnsupportedOperationException(methodName);
        }
        try {
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }
}

/** A second constructor writes the field too. */
class ShapeTwoWriters {

    final Object impl = new Object();

    final Map<String, Method> methods;

    ShapeTwoWriters() {
        methods = initMethodMap(impl);
    }

    ShapeTwoWriters(Map<String, Method> given) {
        methods = given;
    }

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        Class<?> intfClass = loadLoggingClass("ShapeBean");
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            methodsMap.putIfAbsent(m.getName(), m);
        }
        return Collections.unmodifiableMap(methodsMap);
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = methods.get(methodName);
        try {
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }
}

/** The map is returned without the unmodifiable wrapper. */
class ShapeNoWrapper {

    final Object impl = new Object();

    final Map<String, Method> methods = initMethodMap(impl);

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        Class<?> intfClass = loadLoggingClass("ShapeBean");
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            methodsMap.putIfAbsent(m.getName(), m);
        }
        return methodsMap;
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = methods.get(methodName);
        try {
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }
}

/** A second method reads the field. */
class ShapeTwoReaders {

    final Object impl = new Object();

    final Map<String, Method> methods = initMethodMap(impl);

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        Class<?> intfClass = loadLoggingClass("ShapeBean");
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            methodsMap.putIfAbsent(m.getName(), m);
        }
        return Collections.unmodifiableMap(methodsMap);
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = methods.get(methodName);
        try {
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }

    int size() {
        return methods.size();
    }
}

/** The interface is loaded by a name that is no constant. */
class ShapeNoConstant {

    static String intfName = "ShapeBean";

    final Object impl = new Object();

    final Map<String, Method> methods = initMethodMap(impl);

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        Class<?> intfClass = loadLoggingClass(intfName);
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            methodsMap.putIfAbsent(m.getName(), m);
        }
        return Collections.unmodifiableMap(methodsMap);
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = methods.get(methodName);
        try {
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }
}

/** A method other than a constructor writes the field. */
class ShapeWriterNotConstructor {

    final Object impl = new Object();

    Map<String, Method> methods;

    ShapeWriterNotConstructor() {
        init();
    }

    private void init() {
        methods = initMethodMap(impl);
    }

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        Class<?> intfClass = loadLoggingClass("ShapeBean");
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            methodsMap.putIfAbsent(m.getName(), m);
        }
        return Collections.unmodifiableMap(methodsMap);
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = methods.get(methodName);
        try {
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }
}

/** A method other than invoke reads the field. */
class ShapeReaderElsewhere {

    final Object impl = new Object();

    final Map<String, Method> methods = initMethodMap(impl);

    private static Class<?> loadLoggingClass(String className) {
        try {
            return Class.forName(className);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    private Map<String, Method> initMethodMap(Object impl) {
        Class<?> intfClass = loadLoggingClass("ShapeBean");
        final Map<String, Method> methodsMap = new HashMap<>();
        for (Method m : intfClass.getMethods()) {
            methodsMap.putIfAbsent(m.getName(), m);
        }
        return Collections.unmodifiableMap(methodsMap);
    }

    private Method lookup(String methodName) {
        return methods.get(methodName);
    }

    <T> T invoke(String methodName, Object... args) {
        Method m = lookup(methodName);
        try {
            @SuppressWarnings("unchecked")
            T result = (T) m.invoke(impl, args);
            return result;
        } catch (ReflectiveOperationException e) {
            throw ShapeFailure.of(null, e);
        }
    }
}

/**
 * The one allocation of the fixture's exceptions: a merged exception object
 * takes the container of the first object it represents, so allocations in
 * several classes would make the 1-type contexts depend on the order.
 */
class ShapeFailure {

    static RuntimeException of(String message, Throwable cause) {
        return new RuntimeException(message, cause);
    }
}
