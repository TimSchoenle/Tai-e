import java.lang.reflect.Method;
import java.util.Collections;

/**
 * A public method of a public java. class is not affected:
 * Collections.emptyNavigableMap is reached only through the reflective call.
 */
public class EmrPublic {

    public static void main(String[] args) throws Exception {
        Method empty = Collections.class.getMethod("emptyNavigableMap");
        empty.invoke(null);
    }
}
