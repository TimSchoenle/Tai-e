/**
 * Runs RelayJopt, whose relay call gets leak by a direct call, not from a
 * converter, and constructs jopt-simple's MethodInvokingValueConverter
 * reflectively with the Method made. With local stops the relay gives back
 * made, which the reflectively made converter carries, and keeps leak held,
 * which no converter carries.
 */
public class RelayJoptLocal {

    public static void main(String[] args) throws Exception {
        RelayJopt.main(args);
        Class.forName("joptsimple.internal.MethodInvokingValueConverter")
                .getDeclaredConstructors()[0].newInstance(RelayJoptLocal.class.getMethod("made"), RelayJopt.Num.class);
    }

    public static void made() {
    }
}
