import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Constructor;
import java.util.Collections;
import java.util.function.Predicate;

/**
 * EmrCtor with a setAccessible edge whose caller is not known: it opens every
 * member, so the held Constructor.newInstance call is released.
 */
public class EmrCtorOpened {

    public static void main(String[] args) throws Exception {
        Constructor<Collections> init = Collections.class.getDeclaredConstructor();
        Predicate<AccessibleObject> open = AccessibleObject::trySetAccessible;
        open.test(init);
        init.newInstance();
    }
}
