/**
 * Runs RelayJopt and constructs jopt's converter through SecondCaller, a
 * caller in jopt's package whose constructor call the shape does not read:
 * the relay must stop.
 */
public class RelayJoptSecond {

    public static void main(String[] args) throws Exception {
        RelayJopt.main(args);
        joptsimple.internal.SecondCaller.other(RelayJopt.class.getMethod("leak"));
    }
}
