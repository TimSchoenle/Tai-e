/**
 * Runs RelayJopt and calls convert on what field made holds, which
 * MadeHolderPlugin makes an object of jopt's MethodInvokingValueConverter
 * that no new made: the relay must stop.
 */
public class RelayJoptModelMade {

    static Object made;

    public static void main(String[] args) throws Exception {
        RelayJopt.main(args);
        ((joptsimple.internal.ValueConverter) made).convert("1");
    }
}
