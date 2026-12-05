import java.lang.reflect.Field;

/**
 * Field.set of every field of two classes (a class set of two class
 * literals, as a polluted one): a static final field gets nothing, as
 * Field.set refuses it by its specification; a static field that is not final
 * and an instance final field (after setAccessible) do get the value.
 */
public class FieldSetStaticFinal {

    static final Object FINAL = new FsfInit();

    static Object plain = new FsfInit();

    final Object own = new FsfInit();

    public static void main(String[] args) throws Exception {
        Object value = new FsfValue();
        FieldSetStaticFinal base = new FieldSetStaticFinal();
        Class<?> c = args.length > 0 ? FieldSetStaticFinal.class : FsfOther.class;
        for (Field f : c.getDeclaredFields()) {
            f.setAccessible(true);
            f.set(base, value);
        }
    }
}

class FsfOther {

    static final Object OTHER_FINAL = new FsfInit();

    static Object otherPlain = new FsfInit();
}

class FsfInit {
}

class FsfValue {
}
