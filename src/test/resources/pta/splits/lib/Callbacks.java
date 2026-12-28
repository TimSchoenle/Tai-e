/** The selector of the tests gives its methods the call site themselves. */
public class Callbacks {

    public static Object run(Runs.Fn fn) {
        return Runs.apply(fn);
    }
}
