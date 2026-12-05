import java.lang.reflect.Field;

/**
 * One variable stored into one field by a statement (no filter) and by
 * Field.set (the filter of the field's type), in both orders.
 */
class ReflectiveStore {

    static class Holder {
        Object value;
    }

    static Object fixed;

    static Object fixedLate;

    public static void main(String[] args) throws Exception {
        Object v = new Object();
        Holder holder = new Holder();
        fixed = v;
        holder.value = v;
        Field s = ReflectiveStore.class.getDeclaredField("fixed");
        s.set(null, v);
        Field i = Holder.class.getDeclaredField("value");
        i.set(holder, v);
        // the store statement is reached only after the reflective store
        Field l = ReflectiveStore.class.getDeclaredField("fixedLate");
        l.set(null, v);
        id(holder).value = v;
        fixedLate = v;
    }

    static Holder id(Holder h) {
        return h;
    }
}
