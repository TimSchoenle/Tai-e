import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.Method;

/**
 * Field.set can replace the Method in an instance final field after the
 * constructor (px/s116-R1): once another Method object reaches the
 * Method.invoke, the classes held back at the lookup are resolved.
 */
public class RecordCtorSet {

    static final String NEW_INSTANCE =
            "<java.lang.reflect.Constructor: java.lang.Object newInstance(java.lang.Object[])>";

    public static void main(String[] args) throws Exception {
        Class<?> c = args.length > 0 ? RsPoint.class : RsPlain.class;
        RsHelper helper = new RsHelper();
        Constructor<?> k = helper.canonical(c);
        k.newInstance(new Object[]{1, 2});
        PTAAssert.callsExact(NEW_INSTANCE, "<RsPoint: void <init>(int,int)>",
                "<RsPlain: void <init>(int,int)>");
        Field field = RsHelper.class.getDeclaredField("components");
        field.setAccessible(true);
        field.set(helper, Class.class.getMethod("getDeclaredFields"));
    }
}

class RsHelper {

    private final Method components;

    RsHelper() throws NoSuchMethodException {
        components = Class.class.getMethod("getRecordComponents");
    }

    Constructor<?> canonical(Class<?> raw) throws Exception {
        Object[] comps = (Object[]) components.invoke(raw);
        Class<?>[] types = new Class<?>[comps.length];
        for (int i = 0; i < types.length; i++) {
            types[i] = int.class;
        }
        return raw.getDeclaredConstructor(types);
    }
}

record RsPoint(int x, int y) {
}

class RsPlain {

    final int a;

    final int b;

    RsPlain(int a, int b) {
        this.a = a;
        this.b = b;
    }
}
