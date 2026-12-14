import java.lang.reflect.Constructor;
import java.lang.reflect.Method;

/**
 * Option reflection-args-arity: argument arrays of a constant length (three,
 * one, the self-holding hop array) and of a length the analysis does not know
 * (some) reach one relay whose Method objects are every declared method; a
 * second hop passes its array on as the trampoline of sun.reflect.misc does.
 */
public class ArgsArity {

    public static void main(String[] args) throws Exception {
        Method[] methods = ArgsArity.class.getDeclaredMethods();
        Object[] three = new Object[3];
        three[0] = new A();
        Object[] one = new Object[]{new B()};
        Object[] some = new Object[args.length];
        some[0] = new C();
        relay(methods[0], three);
        relay(methods[0], one);
        relay(methods[0], some);
        Method hop = ArgsArity.class.getDeclaredMethod("hop", Method.class, Object.class, Object[].class);
        Object[] bounce = new Object[3];
        bounce[0] = methods[0];
        bounce[1] = new D();
        bounce[2] = bounce;
        hop.invoke(null, bounce);
        Constructor<?>[] constructors = Target.class.getDeclaredConstructors();
        Maker.construct(constructors[0], new Object[]{new E()});
        Late.go(Late.class.getDeclaredMethods()[0]);
    }

    static Object relay(Method m, Object[] params) throws Exception {
        return m.invoke(null, params);
    }

    private static Object hop(Method m, Object obj, Object[] params) throws Exception {
        return m.invoke(obj, params);
    }

    public static void unary(Object p) {
    }

    public static void binary(Object p, Object q) {
    }

    public static void ternary(Object p, Object q, Object r) {
    }

    public static void quaternary(Object p, Object q, Object r, Object s) {
    }

    static final class A {
    }

    static final class B {
    }

    static final class C {
    }

    static final class D {
    }

    static final class E {
    }

    /**
     * Outside the declared methods of ArgsArity, so no relay reaches it.
     */
    static final class Maker {

        static Object construct(Constructor<?> c, Object[] params) throws Exception {
            return c.newInstance(params);
        }
    }

    /**
     * The argument array arrives after the reflective call has its targets:
     * only seed(), a target of that call, makes it.
     */
    static final class Late {

        static Object[] box;

        static Object go(Method m) throws Exception {
            return m.invoke(null, box);
        }

        static void seed() {
            box = new Object[]{new F()};
        }

        public static void one(Object p) {
        }

        public static void two(Object p, Object q) {
        }
    }

    static final class F {
    }

    static final class Target {

        Target(Object p) {
        }

        Target(Object p, Object q) {
        }
    }
}
