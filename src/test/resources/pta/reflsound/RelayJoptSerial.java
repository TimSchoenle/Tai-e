/**
 * Runs RelayJopt and makes a serialization constructor of jopt's converter,
 * which runs no constructor of the converter: with option
 * reflection-dmh-no-reflective the relay must stop.
 */
public class RelayJoptSerial {

    public static void main(String[] args) throws Throwable {
        RelayJopt.main(args);
        sun.reflect.ReflectionFactory.getReflectionFactory().newConstructorForSerialization(
                Class.forName("joptsimple.internal.MethodInvokingValueConverter"));
    }
}
