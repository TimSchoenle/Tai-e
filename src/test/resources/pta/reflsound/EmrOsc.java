import java.io.ObjectStreamClass;
import java.io.Serializable;
import java.lang.reflect.Method;
import java.util.Collections;

/**
 * The JDK opener ObjectStreamClass.getPrivateMethod opens the methods of
 * its constant names only, not Collections.swap.
 */
public class EmrOsc {

    public static void main(String[] args) throws Exception {
        ObjectStreamClass.lookup(EmrSerial.class);
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
    }
}

class EmrSerial implements Serializable {

    private void writeObject(java.io.ObjectOutputStream out) {
    }
}
