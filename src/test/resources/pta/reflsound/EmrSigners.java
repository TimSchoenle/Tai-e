import java.lang.reflect.Method;

/**
 * A relay of the shape of sun.reflect.misc.Trampoline, entered through
 * MethodUtil.invoke, calls the package-private Class.setSigners with an
 * array of this class.
 */
public class EmrSigners {

    public static void main(String[] args) throws Exception {
        Method setSigners = Class.class.getDeclaredMethod("setSigners", Object[].class);
        Class<?> util = Class.forName("sun.reflect.misc.MethodUtil");
        Method invoke = util.getMethod("invoke", Method.class, Object.class, Object[].class);
        invoke.invoke(null, new Object[]{setSigners, EmrSigners.class,
                new Object[]{new EmrSigner[]{new EmrSigner()}}});
    }
}

class EmrSigner {
}
