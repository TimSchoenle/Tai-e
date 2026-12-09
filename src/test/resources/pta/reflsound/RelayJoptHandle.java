import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;

/**
 * Runs RelayJopt and makes a constructor method handle of jopt's converter,
 * whose objects no read construction makes: with option
 * reflection-dmh-no-reflective the relay must stop.
 */
public class RelayJoptHandle {

    public static void main(String[] args) throws Throwable {
        RelayJopt.main(args);
        MethodHandles.lookup().findConstructor(Class.forName("joptsimple.internal.MethodInvokingValueConverter"),
                MethodType.methodType(void.class, java.lang.reflect.Method.class, Class.class));
    }
}
