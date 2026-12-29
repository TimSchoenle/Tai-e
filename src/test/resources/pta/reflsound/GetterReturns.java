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

    static Object marked;

    static Object markedOrNot;

    static Object asked;

    static Object askedByName;

    static Object askedField;

    static Object askedConstructor;

    static Object interfaceConstructor;

    static Object askedBefore;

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
        Class<?> notKnown = Class.forName(new String("GrUnknown"));
        marked = new GrMarked(notKnown).mark.getDeclaredMethods();
        GrMarked holder = new GrMarked(GrMark.class);
        holder.any = args.length == 0 ? notKnown : GrMark.class;
        markedOrNot = holder.any.getDeclaredMethods();
        for (Class<?> c : new Class<?>[]{GrFoo.class, int.class, GrMark.class, notKnown}) {
            ask(c);
        }
        for (Class<?> c : new Class<?>[]{GrAsked.class, GrMark.class}) {
            askByName(c);
        }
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

    /** The shape of the JDK's reader of an annotation type. */
    static void ask(Class<?> c) throws Exception {
        askedBefore = c.getDeclaredMethods();
        if (!c.isAnnotation()) {
            return;
        }
        asked = c.getDeclaredMethods();
    }

    static void askByName(Class<?> c) throws Exception {
        if (c.isAnnotation()) {
            askedByName = c.getDeclaredMethod("value");
            askedField = c.getDeclaredField("CONSTANT");
        } else {
            askedConstructor = c.getDeclaredConstructor();
        }
        if (!c.isInterface()) {
            return;
        }
        interfaceConstructor = c.getDeclaredConstructor();
    }
}

@interface GrMark {
    int CONSTANT = 1;

    int value();
}

class GrAsked {
    static int CONSTANT = 2;

    int value() {
        return CONSTANT;
    }
}

class GrMarked {

    final Class<?> mark;

    Class<?> any;

    GrMarked(Class<?> mark) {
        if (!mark.isAnnotation()) {
            throw new IllegalArgumentException();
        }
        this.mark = mark;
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
