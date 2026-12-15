import java.lang.reflect.Method;

/**
 * Invokes a static method reflectively from a class that is no subclass of
 * its declaring class and lies in another package (EmrHeld, EmrOpenOne,
 * EmrOpenAll).
 */
public class EmrStranger {

    static void call(Method method) throws Exception {
        method.invoke(null);
    }
}
