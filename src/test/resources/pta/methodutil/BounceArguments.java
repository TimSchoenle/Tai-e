import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.List;

import sun.reflect.misc.MethodUtil;

/**
 * Fixture of option reflection-bounce-arguments: each method site* passes every
 * Method of POOL to MethodUtil#invoke with an argument array of its own shape.
 * On the JVM the program prints "site target" for each target that runs.
 */
public class BounceArguments {

    static Method[] pool;

    static String site;

    static boolean flag;

    public static void main(String[] args) throws Exception {
        Class<?> c = BounceArguments.class;
        pool = new Method[]{c.getMethod("none"), c.getMethod("self"), c.getMethod("any", Object.class),
                c.getMethod("text", String.class), c.getMethod("number", int.class),
                c.getMethod("two", Object.class, Object.class)};
        for (Method m : pool) {
            siteNull(m);
            siteCastNull(m);
            siteEmpty(m);
            siteText(m);
            siteNullElement(m);
            siteTwo(m);
            siteParameter(m, new Object[]{"text"});
            siteList(m);
            siteField(m);
            flag = !flag;
            siteEither(m);
            flag = !flag;
            siteEither(m);
        }
        siteReflective();
    }

    static void siteNull(Method m) throws Exception {
        site = "siteNull";
        try {
            MethodUtil.invoke(m, new BounceArguments(), null);
        } catch (IllegalArgumentException e) {
            // the number or the types of the arguments do not fit
        }
    }

    static void siteCastNull(Method m) throws Exception {
        site = "siteCastNull";
        try {
            MethodUtil.invoke(m, new BounceArguments(), (Object[]) null);
        } catch (IllegalArgumentException e) {
            // does not fit
        }
    }

    static void siteEmpty(Method m) throws Exception {
        site = "siteEmpty";
        try {
            MethodUtil.invoke(m, new BounceArguments(), new Object[]{});
        } catch (IllegalArgumentException e) {
            // does not fit
        }
    }

    static void siteText(Method m) throws Exception {
        site = "siteText";
        try {
            MethodUtil.invoke(m, new BounceArguments(), new Object[]{"text"});
        } catch (IllegalArgumentException e) {
            // does not fit
        }
    }

    static void siteNullElement(Method m) throws Exception {
        site = "siteNullElement";
        try {
            MethodUtil.invoke(m, new BounceArguments(), new Object[]{null});
        } catch (IllegalArgumentException e) {
            // does not fit
        }
    }

    static void siteTwo(Method m) throws Exception {
        site = "siteTwo";
        try {
            MethodUtil.invoke(m, new BounceArguments(), new Object[]{"text", null});
        } catch (IllegalArgumentException e) {
            // does not fit
        }
    }

    /** The array comes from elsewhere: nothing is known here. */
    static void siteParameter(Method m, Object[] params) throws Exception {
        site = "siteParameter";
        try {
            MethodUtil.invoke(m, new BounceArguments(), params);
        } catch (IllegalArgumentException e) {
            // does not fit
        }
    }

    /** A length that only the run time knows. */
    static void siteList(Method m) throws Exception {
        List<Object> list = new ArrayList<>();
        for (int i = 0; i < 3; ++i) {
            site = "siteList";
            try {
                MethodUtil.invoke(m, new BounceArguments(), list.toArray());
            } catch (IllegalArgumentException e) {
                // does not fit
            }
            list.add(i);
        }
    }

    static Object[] shared = {1};

    static void siteField(Method m) throws Exception {
        site = "siteField";
        try {
            MethodUtil.invoke(m, new BounceArguments(), shared);
        } catch (IllegalArgumentException e) {
            // does not fit
        }
    }

    /** Two definitions of the array. */
    static void siteEither(Method m) throws Exception {
        site = "siteEither";
        Object[] params = null;
        if (flag) {
            params = new Object[]{"text"};
        }
        try {
            MethodUtil.invoke(m, new BounceArguments(), params);
        } catch (IllegalArgumentException e) {
            // does not fit
        }
    }

    /** No direct call of MethodUtil#invoke. */
    static void siteReflective() throws Exception {
        Method invoke = MethodUtil.class.getMethod("invoke", Method.class, Object.class, Object[].class);
        for (Method m : pool) {
            site = "siteReflective";
            try {
                invoke.invoke(null, m, new BounceArguments(), new Object[]{"text"});
            } catch (InvocationTargetException e) {
                // does not fit
            }
        }
    }

    public static void none() {
        ran("none");
    }

    public void self() {
        ran("self");
    }

    public static void any(Object o) {
        ran("any");
    }

    public static void text(String s) {
        ran("text");
    }

    public static void number(int i) {
        ran("number");
    }

    public static void two(Object a, Object b) {
        ran("two");
    }

    static void ran(String target) {
        System.out.println(site + " " + target);
    }
}
