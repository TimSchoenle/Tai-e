import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;

/**
 * Runs RelayJopt and makes a constructor method handle of a subclass of
 * jopt's converter: with option reflection-dmh-no-reflective the relay must
 * stop.
 */
public class RelayJoptHandleSub {

    public static void main(String[] args) throws Throwable {
        RelayJopt.main(args);
        MethodHandles.lookup().findConstructor(Class.forName("joptsimple.internal.ConverterSub"),
                MethodType.methodType(void.class, java.lang.reflect.Method.class));
    }
}
