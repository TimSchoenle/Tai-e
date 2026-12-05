/**
 * Runs RelayJopt and allocates jopt's MethodInvokingValueConverter by
 * Unsafe.allocateInstance, which calls no constructor (the analysis makes no
 * object for it): the relay must stop.
 */
public class RelayJoptUnsafe {

    static sun.misc.Unsafe unsafe;

    public static void main(String[] args) throws Exception {
        RelayJopt.main(args);
        unsafe.allocateInstance(Class.forName("joptsimple.internal.MethodInvokingValueConverter"));
    }
}
