import java.lang.reflect.Constructor;
import java.lang.reflect.Method;

/**
 * The shape of Gson's getCanonicalRecordConstructor: Class.getRecordComponents
 * returns null for a class that is not a record, so the array length throws
 * before the constructor lookup. canonical reaches the lookup only with the
 * record Point, never with Plain. caught catches the NullPointerException, so
 * its lookup may run with Caught. mixed calls a Method that may be another
 * one than getRecordComponents, so its lookup may run with Plain2. twice
 * assigns the variable of the Method.invoke result a second time, so its
 * length may read an empty array and its lookup may run with Plain3.
 */
public class RecordLookup {

    record Point(Object x) {
    }

    static final class Plain {
        Plain(Object x) {
        }
    }

    static final class Caught {
        Caught(Object x) {
        }
    }

    static final class Plain2 {
        Plain2(Object x) {
        }
    }

    static final class Plain3 {
        Plain3(Object x) {
        }
    }

    private final Method components;

    private final Method mixed;

    private final Method getType;

    RecordLookup(boolean other) throws Exception {
        components = Class.class.getMethod("getRecordComponents");
        mixed = other ? Class.class.getMethod("getInterfaces") : components;
        getType = Class.forName("java.lang.reflect.RecordComponent").getMethod("getType");
    }

    <T> Constructor<T> canonical(Class<T> raw) {
        try {
            Object[] parts = (Object[]) components.invoke(raw);
            Class<?>[] types = new Class<?>[parts.length];
            for (int i = 0; i < parts.length; i++) {
                types[i] = (Class<?>) getType.invoke(parts[i]);
            }
            return raw.getDeclaredConstructor(types);
        } catch (ReflectiveOperationException e) {
            throw new IllegalStateException(e);
        }
    }

    <T> Constructor<T> caught(Class<T> raw) {
        try {
            Object[] parts = (Object[]) components.invoke(raw);
            Class<?>[] types = new Class<?>[parts.length];
            return raw.getDeclaredConstructor(types);
        } catch (ReflectiveOperationException | RuntimeException e) {
            return null;
        }
    }

    <T> Constructor<T> mixed(Class<T> raw) {
        try {
            Object[] parts = (Object[]) mixed.invoke(raw);
            Class<?>[] types = new Class<?>[parts.length];
            return raw.getDeclaredConstructor(types);
        } catch (ReflectiveOperationException e) {
            throw new IllegalStateException(e);
        }
    }

    <T> Constructor<T> twice(Class<T> raw, boolean empty) {
        try {
            Object result = components.invoke(raw);
            if (empty) {
                result = new Object[0];
            }
            Object[] parts = (Object[]) result;
            Class<?>[] types = new Class<?>[parts.length];
            return raw.getDeclaredConstructor(types);
        } catch (ReflectiveOperationException e) {
            throw new IllegalStateException(e);
        }
    }

    public static void main(String[] args) throws Exception {
        RecordLookup lookup = new RecordLookup(args.length > 0);
        Class<?>[] canonical = {Point.class, Plain.class};
        for (Class<?> c : canonical) {
            lookup.canonical(c).newInstance(new Object());
        }
        Class<?>[] caught = {Point.class, Caught.class};
        for (Class<?> c : caught) {
            Constructor<?> k = lookup.caught(c);
            if (k != null) {
                k.newInstance(new Object());
            }
        }
        Class<?>[] mixed = {Point.class, Plain2.class};
        for (Class<?> c : mixed) {
            lookup.mixed(c).newInstance(new Object());
        }
        Class<?>[] twice = {Point.class, Plain3.class};
        for (Class<?> c : twice) {
            lookup.twice(c, args.length > 0).newInstance(new Object());
        }
    }
}
