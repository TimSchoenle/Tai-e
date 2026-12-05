/**
 * Runs RelayJopt and constructs jopt-simple's MethodInvokingValueConverter reflectively;
 * the object reaches no relay, but the relay rule cannot tell what a
 * reflective constructor call writes, so the relay must stop.
 */
public class RelayJoptMade {

    public static void main(String[] args) throws Exception {
        RelayJopt.main(args);
        Class.forName("joptsimple.internal.MethodInvokingValueConverter")
                .getDeclaredConstructors()[0].newInstance(RelayJopt.class.getMethod("leak"), RelayJopt.Num.class);
    }
}
