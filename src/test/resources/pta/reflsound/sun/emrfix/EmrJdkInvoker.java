package sun.emrfix;

import java.lang.reflect.Method;

/**
 * A world class in a JDK package name with a Method.invoke on its
 * parameters: a reflective call whose caller counts as the JDK.
 */
public class EmrJdkInvoker {

    public static Object call(Method m, Object obj) throws Exception {
        return m.invoke(obj);
    }
}
