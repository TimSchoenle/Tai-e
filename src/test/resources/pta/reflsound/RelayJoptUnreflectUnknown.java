import java.lang.invoke.MethodHandles;
import java.lang.reflect.Constructor;

/**
 * Runs RelayJopt and makes a constructor method handle from a Constructor
 * object that is no member object (DmhTestPlugin puts it into
 * unknownConstructor): with option reflection-dmh-no-reflective every relay
 * must stop.
 */
public class RelayJoptUnreflectUnknown {

    static Constructor<?> unknownConstructor;

    public static void main(String[] args) throws Throwable {
        RelayJopt.main(args);
        MethodHandles.lookup().unreflectConstructor(unknownConstructor);
    }
}
