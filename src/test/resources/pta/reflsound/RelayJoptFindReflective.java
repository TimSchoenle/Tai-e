import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.reflect.Method;

/**
 * Runs RelayJopt and calls Lookup.findConstructor reflectively on a Lookup
 * object (DmhTestPlugin puts it into lookup), whose class argument the
 * analysis does not see: with option reflection-dmh-no-reflective the relay
 * must stop.
 */
public class RelayJoptFindReflective {

    static MethodHandles.Lookup lookup;

    public static void main(String[] args) throws Throwable {
        RelayJopt.main(args);
        Method find = MethodHandles.Lookup.class.getMethod("findConstructor", Class.class, MethodType.class);
        call(find, lookup, args);
    }

    static Object call(Method method, Object receiver, Object[] args) throws Exception {
        return method.invoke(receiver, args);
    }
}
