/**
 * Runs RelayJopt and makes, without calling it, a constructor reference of
 * jopt's converter: with option reflection-dmh-no-reflective the relay must
 * stop.
 */
public class RelayJoptLambdaNew {

    public static void main(String[] args) throws Throwable {
        RelayJopt.main(args);
        joptsimple.internal.ConverterHandles.make();
    }
}
