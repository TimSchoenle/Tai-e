import java.lang.reflect.Method;

/**
 * Calls the JDK's sun.reflect.misc.MethodUtil#invoke reflectively (the
 * package is not exported) with work(), and the trampoline's invoke directly
 * by a reflective call of its own with sneak(). With option
 * reflection-trampoline-bounce only MethodUtil's bounce enters the
 * trampoline, so sneak() is not reached.
 */
public class RelayTrampolineDirect {

    public static void main(String[] args) throws Exception {
        Class<?> util = Class.forName("sun.reflect.misc.MethodUtil");
        Method invoke = util.getMethod("invoke", Method.class, Object.class, Object[].class);
        invoke.invoke(null, new Object[]{RelayTrampolineDirect.class.getMethod("work"), null, new Object[0]});
        Class<?> trampoline = Class.forName("sun.reflect.misc.Trampoline");
        Method direct = trampoline.getDeclaredMethod("invoke", Method.class, Object.class, Object[].class);
        direct.invoke(null, new Object[]{RelayTrampolineDirect.class.getMethod("sneak"), null, new Object[0]});
    }

    public static void work() {
    }

    public static void sneak() {
    }
}
