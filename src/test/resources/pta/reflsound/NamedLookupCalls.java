import java.lang.reflect.Method;

/**
 * One helper looks up the methods of two calls.
 */
class NamedLookupCalls {

    public static void main(String[] args) throws Exception {
        first();
        second();
    }

    static void first() throws Exception {
        Method method = find(NamedLookupCalls.class, "one");
        method.invoke(null);
    }

    static void second() throws Exception {
        Method method = find(NamedLookupCalls.class, "two");
        method.invoke(null);
    }

    static Method find(Class<?> c, String name) throws Exception {
        return c.getDeclaredMethod(name);
    }

    static void one() {
    }

    static void two() {
    }
}
