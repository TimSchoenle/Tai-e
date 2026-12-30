import java.lang.reflect.Array;
import java.lang.reflect.Constructor;
import java.util.function.Function;

/** The library half of GetClassUses. */
public class GetClassLib {

    /** Returned to callers that need the class. */
    static Class<?> classOf(Object o) {
        return o == null ? null : o.getClass();
    }

    static Class<?> componentOf(Object array) {
        Class<?> c = classOf(array);
        return c == null ? null : c.getComponentType();
    }

    public static Object[] add(Object[] array, Object element) {
        Object[] longer = (Object[]) Array.newInstance(componentOf(array), array.length + 1);
        System.arraycopy(array, 0, longer, 0, array.length);
        longer[array.length] = element;
        return longer;
    }

    /** Returned to callers that only test the class. */
    static Class<?> testedClassOf(Object o) {
        return o.getClass();
    }

    public static boolean isText(Object o) {
        Class<?> c = testedClassOf(o);
        return c == String.class || CharSequence.class.isAssignableFrom(c);
    }

    public static String describe(Object o) {
        return o.getClass().getName() + " with " + o.getClass().getSimpleName();
    }

    public static boolean isAlike(Object a, Object b) {
        return a.getClass().getClassLoader() == b.getClass().getClassLoader();
    }

    /** Returned to a caller that tests the class, and to one that needs it. */
    static Class<?> laterClassOf(Object o) {
        return o.getClass();
    }

    public static boolean isLater(Object o) {
        return laterClassOf(o).isInterface();
    }

    public static Object another(Object o) throws ReflectiveOperationException {
        return laterClassOf(o).getConstructor().newInstance();
    }

    public static Exception withText(Exception e, String text) throws ReflectiveOperationException {
        return e.getClass().getConstructor(String.class).newInstance(text);
    }

    /** As a pool copies the exception of another thread for its caller. */
    public static Object withCause(Exception e) throws ReflectiveOperationException {
        for (Constructor<?> constructor : e.getClass().getConstructors()) {
            Class<?>[] parameters = constructor.getParameterTypes();
            if (parameters.length == 1 && parameters[0] == Throwable.class) {
                return constructor.newInstance(e);
            }
        }
        return null;
    }

    /** The class goes through a private field. */
    public static class Maker {

        private final Class<?> made;

        public Maker(Object like) {
            made = like.getClass();
        }

        public Object make() throws ReflectiveOperationException {
            return made.getConstructor().newInstance();
        }
    }

    /** The class is read from the field by a method that returns it. */
    static class Keeper {

        private final Class<?> kept;

        Keeper(Object o) {
            kept = o.getClass();
        }

        Class<?> kept() {
            return kept;
        }
    }

    public static Object keptArray(Object array) {
        return Array.newInstance(new Keeper(array).kept().getComponentType(), 1);
    }

    public static Object cast(Object like, Object o) {
        return like.getClass().cast(o);
    }

    public static Object firstOf(Enum<?> constant) {
        return constant.getDeclaringClass().getEnumConstants()[0];
    }

    /** The method is called by a function object, not by its name. */
    public static Object firstByFunction(Enum<?> constant) {
        Function<Enum<?>, Class<?>> declaring = Enum::getDeclaringClass;
        return declaring.apply(constant).getEnumConstants()[0];
    }

    /** One more dimension in each round. */
    public static Object deepen(Object array, int rounds) {
        Object deep = array;
        for (int i = 0; i < rounds; i++) {
            deep = Array.newInstance(deep.getClass(), 1);
        }
        return deep;
    }
}
