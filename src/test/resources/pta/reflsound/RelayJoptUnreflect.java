import java.lang.invoke.MethodHandles;

/**
 * Runs RelayJopt and makes a constructor method handle of jopt's converter
 * from its Constructor object: with option reflection-dmh-no-reflective the
 * relay must stop.
 */
public class RelayJoptUnreflect {

    public static void main(String[] args) throws Throwable {
        RelayJopt.main(args);
        MethodHandles.lookup().unreflectConstructor(
                Class.forName("joptsimple.internal.MethodInvokingValueConverter").getDeclaredConstructors()[0]);
    }
}
