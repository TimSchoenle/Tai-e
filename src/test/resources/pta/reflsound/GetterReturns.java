import java.lang.reflect.Method;

/**
 * Option reflection-getters-model-return: the results of the member array
 * getters of java.lang.Class with the JDK body analysed. The body runs
 * under one context for every call, so the Method[] it allocates is shared:
 * the store into the first result reaches every later result through the
 * body's return.
 */
public class GetterReturns {

    static Object constant;

    static Object declaredFields;

    static Object unknown;

    static Object primitive;

    static Object array;

    static Object direct;

    static Object taken;

    static Object both;

    static Object mixed;

    static Class<?> lambdaClass;

    public static void main(String[] args) throws Exception {
        Method[] first = GrFoo.class.getMethods();
        first[0] = GrBar.class.getMethod("bar");
        constant = GrBaz.class.getMethods();
        declaredFields = GrBaz.class.getDeclaredFields();
        unknown = Class.forName(new String("GrUnknown")).getMethods();
        primitive = int.class.getMethods();
        array = String[].class.getMethods();
        direct = GrIface.class.getMethods();
        // two receivers at one call site: both constants, or one primitive
        Class<?> two = args.length == 0 ? GrFoo.class : GrBaz.class;
        both = two.getMethods();
        Class<?> withPrimitive = args.length == 0 ? GrBaz.class : int.class;
        mixed = withPrimitive.getMethods();
        // the class constant of Runnable also stands for the lambda's class
        taken = Runnable.class.getMethods();
        Runnable r = () -> {
        };
        lambdaClass = r.getClass();
    }
}

class GrFoo {
    public void foo() {
    }
}

class GrBar {
    public void bar() {
    }
}

class GrBaz {
    public int count;

    public void baz() {
    }
}

interface GrIface {
    void run();
}
