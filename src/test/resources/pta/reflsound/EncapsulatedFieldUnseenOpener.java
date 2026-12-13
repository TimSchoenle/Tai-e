import java.lang.reflect.Field;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.function.Predicate;

/**
 * Option reflection-encapsulated-fields-jdk-rules: trySetAccessible through
 * a method reference runs in a frame whose class the call edge does not
 * name, so the check cannot decide what it opens and opens every field: the
 * store of a class without language access happens.
 */
public class EncapsulatedFieldUnseenOpener {

    public static void main(String[] args) throws Exception {
        CopyOnWriteArrayList<Object> list = new CopyOnWriteArrayList<>();
        Field array = CopyOnWriteArrayList.class.getDeclaredField("array");
        Predicate<Field> open = Field::trySetAccessible;
        open.test(array);
        EfuSetter.set(array, list, new Object[]{new EfuValue()});
    }
}

class EfuSetter {

    static void set(Field field, Object base, Object value) throws Exception {
        field.set(base, value);
    }
}

class EfuValue {
}
