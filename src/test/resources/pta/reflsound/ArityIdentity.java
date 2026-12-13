import java.lang.reflect.Method;

/**
 * Options reflection-args-arity and identity-call-passthrough together: the
 * argument array of Method.invoke is the result of an identity call (check),
 * which another caller (main) also calls with an array of unknown length; the
 * reflective callees pass their parameter through an identity (id), which
 * main also calls with its own object.
 */
public class ArityIdentity {

    static Object sink;

    public static void main(String[] args) throws Exception {
        Method[] methods = ArityIdentity.class.getDeclaredMethods();
        Object[] one = new Object[]{new P()};
        Object[] two = new Object[2];
        two[0] = new Q();
        Object[] other = new Object[args.length];
        other[0] = new S();
        Id.check(other);
        sink = Id.id(new R());
        relay(methods[0], one);
        relay(methods[0], two);
    }

    static Object relay(Method m, Object[] params) throws Exception {
        return m.invoke(null, Id.check(params));
    }

    public static Object unary(Object p) {
        return Id.id(p);
    }

    public static Object binary(Object p, Object q) {
        return Id.id(p);
    }

    /**
     * Outside the declared methods of ArityIdentity, so no relay reaches it.
     */
    static final class Id {

        static Object id(Object x) {
            return x;
        }

        static Object[] check(Object[] x) {
            if (x == null) {
                throw new NullPointerException();
            }
            return x;
        }
    }

    static final class P {
    }

    static final class Q {
    }

    static final class R {
    }

    static final class S {
    }
}
