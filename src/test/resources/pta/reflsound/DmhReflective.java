import java.lang.invoke.SerializedLambda;
import java.lang.reflect.Constructor;
import java.lang.reflect.Method;

/**
 * Calls reflectively the Method and Constructor objects that DmhTestPlugin
 * puts into the static fields: members of java.lang.invoke classes that no
 * class of this world names (option reflection-dmh-no-reflective), and its
 * own constructor.
 */
public class DmhReflective {

    static Method dmhMethod;

    static Method holderMethod;

    static Method privateMethod;

    static Constructor<?> dmhConstructor;

    public DmhReflective() {
    }

    public static void main(String[] args) throws Exception {
        Object lambda = new SerializedLambda(DmhReflective.class, "a", "b", "c", 0,
                "d", "e", "f", "g", new Object[0]);
        call(dmhMethod, null, args);
        call(holderMethod, null, args);
        call(privateMethod, lambda, args);
        make(dmhConstructor, args);
        make(DmhReflective.class.getConstructor(), args);
    }

    static void call(Method method, Object receiver, Object[] args) throws Exception {
        method.invoke(receiver, args);
    }

    static void make(Constructor<?> constructor, Object[] args) throws Exception {
        constructor.newInstance(args);
    }
}
