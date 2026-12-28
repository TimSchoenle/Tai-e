import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;

/**
 * Method.invoke on methods found by enumeration: the sites named tested*
 * call only methods that passed a test, the others call any of them.
 */
public class TestedMethodSites {

    @Retention(RetentionPolicy.RUNTIME)
    @interface Factory {
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Other {
    }

    static class Target {
        @Factory
        static void marked() {
        }

        @Other
        static void other() {
        }

        static void plain() {
        }
    }

    static Method annotated(Class<?> k) {
        for (Method m : k.getDeclaredMethods()) {
            if (m.isAnnotationPresent(Factory.class) && Modifier.isStatic(m.getModifiers())) {
                return m;
            }
        }
        return null;
    }

    static Method negated(Class<?> k) {
        for (Method m : k.getDeclaredMethods()) {
            if (!m.isAnnotationPresent(Factory.class)) {
                return m;
            }
        }
        return null;
    }

    static Method oneOfTwoReturns(Class<?> k, boolean any) {
        for (Method m : k.getDeclaredMethods()) {
            if (any) {
                return m;
            }
            if (m.isAnnotationPresent(Factory.class)) {
                return m;
            }
        }
        return null;
    }

    static Method testedOrFirst(Class<?> k) {
        for (Method m : k.getDeclaredMethods()) {
            if (m.isAnnotationPresent(Factory.class)) {
                return m;
            }
        }
        return k.getDeclaredMethods()[0];
    }

    static Method eitherTest(Class<?> k) {
        for (Method m : k.getDeclaredMethods()) {
            if (m.isAnnotationPresent(Factory.class) || m.getName().equals("plain")) {
                return m;
            }
        }
        return null;
    }

    static void testedAnnotation(Class<?> k) throws Exception {
        Method m = annotated(k);
        m.invoke(null);
    }

    static void foundAnnotation(Class<?> k) throws Exception {
        for (Method m : k.getDeclaredMethods()) {
            Factory found = m.getAnnotation(Factory.class);
            if (found != null) {
                m.invoke(null);
            }
        }
    }

    static void foundNoAnnotation(Class<?> k) throws Exception {
        for (Method m : k.getDeclaredMethods()) {
            if (m.getAnnotation(Factory.class) == null) {
                m.invoke(null);
            }
        }
    }

    static void foundOnTheNeighbour(Class<?> k) throws Exception {
        Method[] all = k.getDeclaredMethods();
        for (int i = 0; i + 1 < all.length; i++) {
            Method neighbour = all[i];
            Method m = all[i + 1];
            if (neighbour.getAnnotation(Factory.class) != null) {
                m.invoke(null);
            }
        }
    }

    static void testedName(Class<?> k) throws Exception {
        Method found = null;
        for (Method m : k.getDeclaredMethods()) {
            if (m.getName().equals("plain")) {
                found = m;
            }
        }
        found.invoke(null);
    }

    static void testedNameReversed(Class<?> k) throws Exception {
        for (Method m : k.getDeclaredMethods()) {
            if ("other".equals(m.getName())) {
                m.invoke(null);
            }
        }
    }

    static void notAnnotation(Class<?> k) throws Exception {
        Method m = negated(k);
        m.invoke(null);
    }

    static void twoReturns(Class<?> k) throws Exception {
        Method m = oneOfTwoReturns(k, k != null);
        m.invoke(null);
    }

    static void oneReturnUntested(Class<?> k) throws Exception {
        Method m = testedOrFirst(k);
        m.invoke(null);
    }

    static void either(Class<?> k) throws Exception {
        Method m = eitherTest(k);
        m.invoke(null);
    }

    static void otherMethodTested(Class<?> k) throws Exception {
        Method last = null;
        Method found = null;
        for (Method m : k.getDeclaredMethods()) {
            if (m.getName().equals("plain")) {
                found = last;
            }
            last = m;
        }
        if (found != null) {
            found.invoke(null);
        }
    }

    static void oneDefinitionUntested(Class<?> k) throws Exception {
        Method found = k.getDeclaredMethods()[0];
        for (Method m : k.getDeclaredMethods()) {
            if (m.getName().equals("plain")) {
                found = m;
            }
        }
        found.invoke(null);
    }

    static void neighbourTested(Class<?> k) throws Exception {
        Method[] all = k.getDeclaredMethods();
        Method called = all[0];
        Method neighbour = all[1];
        if (neighbour.getName().equals("plain")) {
            called.invoke(null);
        }
    }

    static void nameOfAnEarlierValue(Class<?> k) throws Exception {
        Method[] all = k.getDeclaredMethods();
        Method m = all[0];
        String name = m.getName();
        if (all.length > 1) {
            m = all[1];
            if (name.equals("plain")) {
                m.invoke(null);
            }
        }
        m.hashCode();
    }

    static void parameter(Method m) throws Exception {
        m.invoke(null);
    }

    public static void main(String[] args) throws Exception {
        Class<?> k = Target.class;
        testedAnnotation(k);
        foundAnnotation(k);
        foundNoAnnotation(k);
        foundOnTheNeighbour(k);
        testedName(k);
        testedNameReversed(k);
        notAnnotation(k);
        twoReturns(k);
        oneReturnUntested(k);
        either(k);
        otherMethodTested(k);
        oneDefinitionUntested(k);
        neighbourTested(k);
        nameOfAnEarlierValue(k);
        parameter(k.getDeclaredMethods()[0]);
    }
}
