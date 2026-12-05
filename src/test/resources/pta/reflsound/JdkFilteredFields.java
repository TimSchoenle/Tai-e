import java.lang.ref.SoftReference;
import java.lang.reflect.Field;

/**
 * Core reflection never returns the fields that
 * jdk.internal.reflect.Reflection's fieldFilterMap lists (Class.classData
 * among them, every field of Field): no Field object of them, so Field.set
 * cannot reach them. Class.reflectionData is not filtered.
 */
public class JdkFilteredFields {

    static Field[] classFields;

    static Field[] fieldFields;

    static Field named;

    public static void main(String[] args) throws Exception {
        classFields = Class.class.getDeclaredFields();
        fieldFields = Field.class.getDeclaredFields();
        named = Class.class.getDeclaredField("classData");
        Object value = new SoftReference<Object>(null);
        for (Field f : classFields) {
            f.setAccessible(true);
            f.set(JdkFilteredFields.class, value);
        }
    }
}
