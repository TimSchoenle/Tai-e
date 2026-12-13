import java.lang.reflect.Method;
import java.util.Collections;

/**
 * Option reflection-encapsulated-methods:jdk-rules (s120 fx55): a class
 * outside the JDK calls the private static Collections.swap(Object[], int,
 * int) by Method.invoke after its own setAccessible, which
 * checkCanSetAccessible refuses. The other cases of the option are the
 * Emr*.java fixtures of this directory.
 */
public class EncapsulatedMethodRules {

    public static void main(String[] args) throws Exception {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        swap.setAccessible(true);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
    }
}
