import java.lang.reflect.Constructor;
import java.util.Collections;

/** Constructor.newInstance of the private constructor of a java. class, never opened. */
public class EmrCtor {

    public static void main(String[] args) throws Exception {
        Constructor<Collections> init = Collections.class.getDeclaredConstructor();
        init.newInstance();
    }
}
