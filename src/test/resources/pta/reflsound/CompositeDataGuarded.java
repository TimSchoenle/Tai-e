import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Method;
import java.util.Collections;
import javax.management.openmbean.CompositeDataInvocationHandler;

/**
 * Hands Method objects to the JDK's CompositeDataInvocationHandler#invoke,
 * whose Method.invoke (line 174 of JDK 25) runs only for a Method declared by
 * java.lang.Object: AccessibleObject.setAccessible(AccessibleObject[],
 * boolean) with the Method object of Collections.swap (without option
 * reflection-composite-data-object-guard that edge, from a JDK caller, opens
 * every member, and main's own call of the private swap goes through),
 * CompositeDataInvocationHandler.getCompositeData (declared by the handler),
 * and Object.hashCode and Object.getClass (declared by Object, kept). main's
 * own Method.invoke of getCompositeData is no guarded site and keeps it. Not
 * meant to run (the handler refuses a null CompositeData).
 */
public class CompositeDataGuarded {

    public static void main(String[] args) throws Throwable {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        Method setAccessible = AccessibleObject.class.getMethod("setAccessible",
                AccessibleObject[].class, boolean.class);
        CompositeDataInvocationHandler handler = new CompositeDataInvocationHandler(null);
        handler.invoke(null, setAccessible, new Object[]{new AccessibleObject[]{swap}, true});
        handler.invoke(null, CompositeDataInvocationHandler.class.getMethod("getCompositeData"), null);
        handler.invoke(null, Object.class.getMethod("hashCode"), null);
        handler.invoke(null, Object.class.getMethod("getClass"), null);
        CompositeDataInvocationHandler.class.getMethod("getCompositeData").invoke(handler);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
    }
}
