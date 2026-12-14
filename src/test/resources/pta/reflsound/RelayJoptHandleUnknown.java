import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;

/**
 * Runs RelayJopt and makes a constructor method handle of a class the
 * analysis cannot name (DmhTestPlugin puts it into unknownClass): with
 * option reflection-dmh-no-reflective the relay must stop.
 */
public class RelayJoptHandleUnknown {

    static Class<?> unknownClass;

    public static void main(String[] args) throws Throwable {
        RelayJopt.main(args);
        MethodHandles.lookup().findConstructor(unknownClass, MethodType.methodType(void.class));
    }
}
