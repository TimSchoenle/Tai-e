import java.lang.reflect.Method;

/**
 * Calls reflectively, on a DirectMethodHandle$Special receiver
 * (DmhTestPlugin puts the objects into the static fields), a method of
 * DirectMethodHandle that Special overrides, one that it does not override,
 * and Special's own override: option reflection-dmh-no-reflective drops only
 * the edge whose dispatched target DirectMethodHandle declares.
 */
public class DmhNested {

    static Method dmhCheckReceiver;

    static Method dmhMemberName;

    static Method specialCheckReceiver;

    static Object specialReceiver;

    public static void main(String[] args) throws Exception {
        callOverridden(dmhCheckReceiver, specialReceiver, args);
        callInherited(dmhMemberName, specialReceiver, args);
        callOverride(specialCheckReceiver, specialReceiver, args);
    }

    static void callOverridden(Method method, Object receiver, Object[] args) throws Exception {
        method.invoke(receiver, args);
    }

    static void callInherited(Method method, Object receiver, Object[] args) throws Exception {
        method.invoke(receiver, args);
    }

    static void callOverride(Method method, Object receiver, Object[] args) throws Exception {
        method.invoke(receiver, args);
    }
}
