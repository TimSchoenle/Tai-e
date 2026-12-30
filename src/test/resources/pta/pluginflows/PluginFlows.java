import java.lang.reflect.Method;
import java.util.function.Supplier;

/**
 * Values that move without a statement: captured by a lambda, copied between
 * arrays, passed to and returned by a method called by reflection.
 */
class PluginFlows {

    static Object seen;

    public static void main(String[] args) throws Exception {
        captured(new Captured());
        copied(new Copied());
        reflected(new Passed());
        seen = Started.kept;
    }

    static void captured(Captured value) {
        Supplier<Object> supplier = () -> value;
        seen = supplier.get();
    }

    static void copied(Copied value) {
        Object[] from = {value};
        Object[] to = new Object[1];
        System.arraycopy(from, 0, to, 0, 1);
        seen = to[0];
    }

    static void reflected(Passed value) throws Exception {
        Method method = PluginFlows.class.getDeclaredMethod("same", Object.class);
        Object result = method.invoke(null, value);
        seen = result;
    }

    static Object same(Object parameter) {
        return parameter;
    }

    /**
     * Its initializer runs because a plugin starts the class; its statements
     * are ordinary ones all the same.
     */
    static class Started implements WithBody {

        static Object kept;

        static {
            Object made = new Passed();
            Object[] array = {made};
            kept = array[0];
        }
    }

    /**
     * No statement starts it.
     */
    static class Touched implements WithBody {

        static Object kept = new Passed();
    }

    /**
     * Starts with each class that implements it, as it has a default method.
     */
    interface WithBody {

        Object HELD = new Object();

        default Object held() {
            return HELD;
        }
    }

    static class Captured {
    }

    static class Copied {
    }

    static class Passed {
    }
}
