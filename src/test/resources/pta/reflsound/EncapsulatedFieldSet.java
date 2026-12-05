import java.lang.reflect.Field;
import java.util.ArrayList;

/**
 * Field.set of a private field of a java. class from outside the JDK: the
 * caller has no language access, and setAccessible of an application class
 * cannot open java.base (InaccessibleObjectException), so the store never
 * happens. Field.set of the application's own private field does.
 */
public class EncapsulatedFieldSet {

    private Object own;

    public static void main(String[] args) throws Exception {
        ArrayList<Object> list = new ArrayList<>();
        Field data = ArrayList.class.getDeclaredField("elementData");
        data.setAccessible(true);
        data.set(list, new Object[]{new EfsValue()});
        Field own = EncapsulatedFieldSet.class.getDeclaredField("own");
        own.set(new EncapsulatedFieldSet(), new EfsValue());
    }
}

class EfsValue {
}
