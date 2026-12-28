import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/**
 * Methods that were tested and are then handed to a method that calls them,
 * as the reader of annotation members of JMX does. Each site has a caller of
 * Method.invoke of its own.
 */
public class TestedMethodArgumentSites {

    @Retention(RetentionPolicy.RUNTIME)
    @interface Key {
        String value();
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Other {
    }

    static class Target {
        @Key("one")
        public static void first() {
        }

        @Other
        public static void second() {
        }

        public static void third() {
        }
    }

    // sites whose test is read

    static void notNull() throws Exception {
        for (Method m : Target.class.getMethods()) {
            Key key = m.getAnnotation(Key.class);
            if (key != null) {
                String name = key.value();
                try {
                    callNotNull(m, name);
                } catch (RuntimeException e) {
                    throw e;
                }
            }
        }
    }

    static void callNotNull(Method m, String name) throws Exception {
        m.invoke(null);
    }

    static void present() throws Exception {
        for (Method m : Target.class.getMethods()) {
            if (m.isAnnotationPresent(Other.class)) {
                callPresent(m);
            }
        }
    }

    static void callPresent(Method m) throws Exception {
        m.invoke(null);
    }

    static void named() throws Exception {
        for (Method m : Target.class.getMethods()) {
            if (m.getName().equals("third")) {
                callNamed("a third", m);
            }
        }
    }

    static void callNamed(String text, Method m) throws Exception {
        m.invoke(null);
    }

    /** The first use follows a test, the second none. */
    static void twoCalls() throws Exception {
        for (Method m : Target.class.getMethods()) {
            if (m.getAnnotation(Key.class) != null) {
                callTwo(m);
            }
            callAfter(m);
        }
    }

    static void callTwo(Method m) throws Exception {
        m.invoke(null);
    }

    static void callAfter(Method m) throws Exception {
        m.invoke(null);
    }

    // sites that keep everything

    static void isNull() throws Exception {
        for (Method m : Target.class.getMethods()) {
            if (m.getAnnotation(Key.class) == null) {
                callIsNull(m);
            }
        }
    }

    static void callIsNull(Method m) throws Exception {
        m.invoke(null);
    }

    /** The annotation is that of another method. */
    static void otherMethod() throws Exception {
        Method[] all = Target.class.getMethods();
        for (int i = 0; i + 1 < all.length; i++) {
            Method other = all[i];
            Method m = all[i + 1];
            Key key = other.getAnnotation(Key.class);
            if (key != null) {
                callOther(m);
            }
        }
    }

    static void callOther(Method m) throws Exception {
        m.invoke(null);
    }

    /** The variable changes between the test and the call. */
    static void changed() throws Exception {
        Method[] all = Target.class.getMethods();
        for (int i = 0; i + 1 < all.length; i++) {
            Method m = all[i];
            if (m.getAnnotation(Key.class) != null) {
                m = all[i + 1];
                callChanged(m);
            }
            m.getName();
        }
    }

    static void callChanged(Method m) throws Exception {
        m.invoke(null);
    }

    /** The call is also reached past the test. */
    static void joined() throws Exception {
        for (Method m : Target.class.getMethods()) {
            if (m.getAnnotation(Key.class) != null || m.getParameterCount() == 0) {
                callJoined(m);
            }
        }
    }

    static void callJoined(Method m) throws Exception {
        m.invoke(null);
    }

    /** The test stands in another method. */
    static void testedElsewhere() throws Exception {
        for (Method m : Target.class.getMethods()) {
            if (hasKey(m)) {
                callElsewhere(m);
            }
        }
    }

    static boolean hasKey(Method m) {
        return m.getAnnotation(Key.class) != null;
    }

    static void callElsewhere(Method m) throws Exception {
        m.invoke(null);
    }

    /** The test of a stream. */
    static void filtered() throws Exception {
        for (Method m : Arrays.stream(Target.class.getMethods())
                .filter(one -> one.isAnnotationPresent(Key.class)).toArray(Method[]::new)) {
            callFiltered(m);
        }
    }

    static void callFiltered(Method m) throws Exception {
        m.invoke(null);
    }

    /** The tested methods go through a list. */
    static void collected() throws Exception {
        List<Method> tested = new ArrayList<>();
        for (Method m : Target.class.getMethods()) {
            if (m.isAnnotationPresent(Key.class)) {
                tested.add(m);
            }
        }
        tested.add(Target.class.getMethod("third"));
        for (Method m : tested) {
            callCollected(m);
        }
    }

    static void callCollected(Method m) throws Exception {
        m.invoke(null);
    }

    public static void main(String[] args) throws Exception {
        notNull();
        present();
        named();
        twoCalls();
        isNull();
        otherMethod();
        changed();
        joined();
        testedElsewhere();
        filtered();
        collected();
    }
}
