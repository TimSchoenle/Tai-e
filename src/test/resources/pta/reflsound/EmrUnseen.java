import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Method;
import java.util.Collections;
import java.util.function.Predicate;

/** A setAccessible edge whose caller is not known opens every member. */
public class EmrUnseen {

    public static void main(String[] args) throws Exception {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        Predicate<AccessibleObject> open = AccessibleObject::trySetAccessible;
        open.test(swap);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
    }
}
