import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.invoke.SerializedLambda;
import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Method;
import java.security.AccessController;

/**
 * Calls the JDK's sun.reflect.misc.MethodUtil#invoke reflectively (the
 * package is not exported) with Methods the trampoline's
 * ensureInvocableMethod refuses (Method.getName, declared by
 * java.lang.reflect.Method; AccessController.getContext;
 * MethodHandles.lookup and MethodType.methodType, of java.lang.invoke) and
 * with Methods it lets through: AccessibleObject.isAccessible (declared by
 * AccessibleObject, called on a Method), Object.toString on a SerializedLambda
 * (dispatches to SerializedLambda.toString, declared in java.lang.invoke, but the
 * Method denotes Object.toString) and work(). With option
 * reflection-trampoline-invocable the trampoline calls only the latter.
 */
public class TrampolineDeclared {

    static Method util;

    public static void main(String[] args) throws Exception {
        util = Class.forName("sun.reflect.misc.MethodUtil")
                .getMethod("invoke", Method.class, Object.class, Object[].class);
        Method getName = Method.class.getMethod("getName");
        bounce(getName, getName);
        bounce(AccessController.class.getMethod("getContext"), null);
        bounce(MethodHandles.class.getMethod("lookup"), null);
        bounce(MethodType.class.getMethod("methodType", Class.class), null);
        bounce(AccessibleObject.class.getMethod("isAccessible"), getName);
        bounce(Object.class.getMethod("toString"), new SerializedLambda(Object.class, "a", "b", "c", 0,
                "d", "e", "f", "g", new Object[0]));
        bounce(TrampolineDeclared.class.getMethod("work"), null);
    }

    static void bounce(Method m, Object receiver) throws Exception {
        util.invoke(null, new Object[]{m, receiver, new Object[0]});
    }

    public static void work() {
    }
}
