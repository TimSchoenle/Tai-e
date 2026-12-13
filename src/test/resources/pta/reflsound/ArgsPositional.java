import java.lang.reflect.Method;

/**
 * Reflective calls whose argument arrays the type matcher's look resolves
 * (a new Object[]{...} right at the call) and one it does not (the array is
 * a parameter). With option reflection-args-positional, x and y of two()
 * get only the element of their index from the resolved calls: x the A and
 * the C, y the B and the D (resolved), plus the E and F of the unresolved
 * call in both; z of three() gets only its own element; the constructor of
 * Pair gets the A and the B, the instance method pair() the C and the D,
 * each at its index.
 */
public class ArgsPositional {

    static class A {
    }

    static class B {
    }

    static class C {
    }

    static class D {
    }

    static class E {
    }

    public static class Pair {

        public Pair(Object x, Object y) {
        }
    }

    static class F {
    }

    public static void main(String[] args) throws Exception {
        Method two = ArgsPositional.class.getMethod("two", Object.class, Object.class);
        two.invoke(null, new Object[]{new A(), new B()});
        Object c = new C();
        two.invoke(null, c, new D());
        unresolved(two, new Object[]{new E(), new F()});
        Method three = ArgsPositional.class.getMethod("three", Object.class, Object.class, Object.class);
        three.invoke(null, new Object[]{null, new A(), new C()});
        ArgsPositional.Pair.class.getConstructor(Object.class, Object.class).newInstance(new A(), new B());
        Method pair = ArgsPositional.class.getMethod("pair", Object.class, Object.class);
        pair.invoke(new ArgsPositional(), new C(), new D());
    }

    static void unresolved(Method m, Object[] params) throws Exception {
        m.invoke(null, params);
    }

    public static void two(Object x, Object y) {
    }

    public void pair(Object x, Object y) {
    }

    public static void three(Object v, Object w, Object z) {
    }
}
