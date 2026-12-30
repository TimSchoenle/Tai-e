import java.lang.reflect.Array;
import java.util.EnumSet;
import java.util.HashSet;
import java.util.Set;

/**
 * Fixture of GetClassUsesTest: Object.getClass() on arrays, and in the code
 * of the platform (BasicPermission, EnumSet), for the uses that need the class and for
 * those that only test it. Each method of one parameter is given the objects of one
 * use and checks in a real run that their class is the named one.
 */
public class GetClassUses {

    static final Set<String> SEEN = new HashSet<>();

    static class A {
    }

    static class B {
    }

    static class C {
    }

    public static class Made {
        public Made() {
        }
    }

    public static class Later {
        public Later() {
        }
    }

    public static class Told extends Exception {
        public Told(String text) {
            super(text);
        }
    }

    public static class Caused extends Exception {
        public Caused() {
        }

        public Caused(Throwable cause) {
            super(cause);
            caused(this);
        }
    }

    enum Plain {
        ONE, TWO
    }

    enum Bodies {
        ONE {
            @Override
            int size() {
                return 1;
            }
        }, TWO {
            @Override
            int size() {
                return 2;
            }
        };

        abstract int size();
    }

    enum Function {
        ONE, TWO
    }

    static void added(Object o) {
        check(o.getClass(), "[LGetClassUses$A;");
    }

    static void component(Object o) {
        check(o.getClass(), "[LGetClassUses$B;");
    }

    static void kept(Object o) {
        check(o.getClass(), "[LGetClassUses$C;");
    }

    static void later(Object o) {
        check(o.getClass(), "GetClassUses$Later");
    }

    static void told(Object o) {
        check(o.getClass(), "GetClassUses$Told");
    }

    static void caused(Object o) {
        check(o.getClass(), "GetClassUses$Caused");
    }

    static void copied(Object o) {
        check(o.getClass(), "GetClassUses$Caused");
    }

    static void made(Object o) {
        check(o.getClass(), "GetClassUses$Made");
    }

    static void cast(Object o) {
        check(o.getClass(), "GetClassUses$B");
    }

    static void plainFirst(Object o) {
        check(o.getClass(), "GetClassUses$Plain");
    }

    static void bodiesFirst(Object o) {
        check(o.getClass(), "GetClassUses$Bodies$1");
    }

    static void functionFirst(Object o) {
        check(o.getClass(), "GetClassUses$Function");
    }

    static void plainClass(Object o) {
        check(o, "GetClassUses$Plain");
    }

    static void bodiesClass(Object o) {
        check(o, "GetClassUses$Bodies");
    }

    static void deep(Object o) {
        check(o.getClass(), "[[[[[LGetClassUses$A;");
    }

    static void check(Object type, String name) {
        if (!((Class<?>) type).getName().equals(name)) {
            throw new AssertionError(type + " is not " + name);
        }
        SEEN.add(name);
    }

    public static void main(String[] args) throws Exception {
        added(GetClassLib.add(new A[1], new A()));
        component(Array.newInstance(new B[1].getClass().getComponentType(), 1));
        kept(GetClassLib.keptArray(new C[1]));
        GetClassLib.isText(new A[1]);
        GetClassLib.describe(new A[1]);
        GetClassLib.isAlike(new A[1], new B[1]);
        GetClassLib.isLater(new Later());
        later(GetClassLib.another(new Later()));
        told(GetClassLib.withText(new Told("a"), "b"));
        new RuntimePermission("a").newPermissionCollection();
        EnumSet.of(Bodies.ONE);
        copied(GetClassLib.withCause(new Caused()));
        made(new GetClassLib.Maker(new Made()).make());
        cast(GetClassLib.cast(new B(), new B()));
        plainFirst(GetClassLib.firstOf(Plain.TWO));
        bodiesFirst(GetClassLib.firstOf(Bodies.TWO));
        functionFirst(GetClassLib.firstByFunction(Function.TWO));
        plainClass(Plain.ONE.getDeclaringClass());
        bodiesClass(Bodies.ONE.getDeclaringClass());
        deep(GetClassLib.deepen(new A[1], 4));
    }
}
