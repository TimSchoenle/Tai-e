import java.lang.reflect.Array;

/**
 * The class objects of the primitive types: the field TYPE of each box, which
 * {@code int.class} reads, arrays made of them, and a method looked up by
 * them.
 */
public class PrimitiveClasses {

    static class Target {

        public static Object of(int number) {
            return new Target();
        }
    }

    static void booleanType(Object o) {
        check(o, "boolean");
    }

    static void byteType(Object o) {
        check(o, "byte");
    }

    static void charType(Object o) {
        check(o, "char");
    }

    static void shortType(Object o) {
        check(o, "short");
    }

    static void intType(Object o) {
        check(o, "int");
    }

    static void longType(Object o) {
        check(o, "long");
    }

    static void floatType(Object o) {
        check(o, "float");
    }

    static void doubleType(Object o) {
        check(o, "double");
    }

    static void voidType(Object o) {
        check(o, "void");
    }

    static void intArray(Object o) {
        check(o.getClass(), "[I");
    }

    static void longArrayArray(Object o) {
        check(o.getClass(), "[[J");
    }

    static void grown(Object o) {
        check(o.getClass(), "[B");
    }

    static void called(Object o) {
        check(o.getClass(), "PrimitiveClasses$Target");
    }

    static void check(Object type, String name) {
        if (!((Class<?>) type).getName().equals(name)) {
            throw new AssertionError(type + " is not " + name);
        }
    }

    /** Makes the array as a library does that adds to an array of any type. */
    static Object grow(Object array, Class<?> component) {
        return array != null ? array : Array.newInstance(component, 1);
    }

    public static void main(String[] args) throws Exception {
        booleanType(boolean.class);
        byteType(byte.class);
        charType(char.class);
        shortType(short.class);
        intType(int.class);
        longType(long.class);
        floatType(float.class);
        doubleType(double.class);
        voidType(void.class);
        intArray(Array.newInstance(int.class, 2));
        longArrayArray(Array.newInstance(long.class, new int[2]));
        grown(grow(null, Byte.TYPE));
        called(Target.class.getMethod("of", int.class).invoke(null, 1));
    }
}
