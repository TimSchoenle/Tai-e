import java.lang.reflect.Array;
import java.lang.reflect.Method;

/** One call for all lookups: its classes and its names come one after the other. */
public class Lookups {

    public static Method find(Class<?> type, String name) throws Exception {
        return type.getMethod(name);
    }

    public static Method findDeclared(Class<?> type, String name) throws Exception {
        return type.getDeclaredMethod(name);
    }

    public static Object deepen(Object array, int rounds) {
        Object deep = array;
        for (int i = 0; i < rounds; i++) {
            deep = Array.newInstance(deep.getClass(), 1);
        }
        return deep;
    }
}
