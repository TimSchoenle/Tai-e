import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/**
 * As EmrOpenAllTriggers, and hands the Method object of
 * AccessibleObject.trySetAccessible() with the Method object of
 * Collections.swap as receiver to a Method.invoke whose caller counts as the
 * JDK (sun.emrfix.EmrJdkInvoker): without option
 * reflection-openers-reflective-receivers that edge opens every member. Its own
 * reflective trySetAccessible of rotate1 (a caller outside the JDK) opens
 * nothing.
 */
public class EmrOpenAllReceiver {

    public static void main(String[] args) throws Exception {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        Method trySetAccessible = AccessibleObject.class.getMethod("trySetAccessible");
        sun.emrfix.EmrJdkInvoker.call(trySetAccessible, swap);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
        Method rotate1 = Collections.class.getDeclaredMethod("rotate1", List.class, int.class);
        rotate1.invoke(null, new Object[]{new ArrayList<Object>(), 1});
        trySetAccessible.invoke(rotate1);
    }
}
