import java.lang.reflect.Constructor;
import java.lang.reflect.Method;
import java.util.Collections;

/**
 * Calls the private no-arg constructor and the private
 * Collections.swap(Object[], int, int) reflectively, without opening them;
 * the test plugin feeds both member objects to the setAccessible call of
 * ObjectStreamClass.getExternalizableConstructor, as a merged pool would.
 * The other classes give the shapes of option
 * reflection-openers-site-members their members.
 */
public class EmrSiteMembers {

    public static void main(String[] args) throws Exception {
        Constructor<Collections> ctor = Collections.class.getDeclaredConstructor();
        ctor.newInstance();
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
        EmrProvider.provider();
        EmrProvider.provider(1);
        new EmrProviderInstance(1).provider();
        EmrEnum.values();
        EmrEnum.values(1);
        EmrEnum.valueOf("A");
        EmrHidden.provider();
        EmrHidden.values();
        new EmrPublicCtor(1);
    }
}

class EmrHidden {

    static EmrHidden provider() {
        return new EmrHidden();
    }

    static Object[] values() {
        return new Object[0];
    }
}

class EmrPublicCtor {

    public EmrPublicCtor(int i) {
    }
}

class EmrProvider {

    public static EmrProvider provider() {
        return new EmrProvider();
    }

    public static EmrProvider provider(int i) {
        return new EmrProvider();
    }
}

class EmrProviderInstance {

    EmrProviderInstance(int i) {
    }

    public EmrProviderInstance provider() {
        return this;
    }
}

enum EmrEnum {
    A;

    public static EmrEnum[] values(int i) {
        return values();
    }
}
