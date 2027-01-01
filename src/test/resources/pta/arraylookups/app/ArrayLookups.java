import java.lang.reflect.Method;

/** Looks methods up on classes of arrays; a name and an array class come only by reflective calls. */
public class ArrayLookups {

    static class Text {
        @Override
        public String toString() {
            return "hashCode";
        }
    }

    public static class More {
        public static Object more() {
            return new Text[1];
        }
    }

    public static void main(String[] args) throws Exception {
        Class<?> deep = Lookups.deepen(new More[1], 3).getClass();
        // the first name and the first class are known at once, the next name only by the answer
        Method first = Lookups.find(int[].class, "toString");
        String lateName = (String) first.invoke(new Text());
        Method second = Lookups.find(deep, lateName);
        Object lateArray = More.class.getMethod("more").invoke(null);
        Method third = Lookups.find(Lookups.deepen(lateArray, 1).getClass(), "getClass");
        System.out.println(first + " " + second + " " + third);
        try {
            Lookups.findDeclared(deep, "notify");
        } catch (NoSuchMethodException expected) {
            System.out.println(expected);
        }
        Lookups.findDeclared(Text.class, "toString");
    }
}
