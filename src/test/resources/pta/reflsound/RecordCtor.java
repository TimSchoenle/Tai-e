import java.lang.reflect.Constructor;
import java.lang.reflect.Method;
import java.lang.reflect.RecordComponent;

/**
 * Canonical record constructor lookups, the shape of gson's
 * RecordSupportedHelper.getCanonicalRecordConstructor (px/s116-R1): with
 * reflection-record-guard a non-record receiver class, whose
 * getRecordComponents() is null, never yields a constructor there; every
 * lookup outside the proven shape keeps every receiver class.
 */
public class RecordCtor {

    static final String NEW_INSTANCE =
            "<java.lang.reflect.Constructor: java.lang.Object newInstance(java.lang.Object[])>";

    static final String POINT = "<RcPoint: void <init>(int,int)>";

    static final String PLAIN = "<RcPlain: void <init>(int,int)>";

    public static void main(String[] args) throws Exception {
        Class<?> c = args.length > 0 ? RcPoint.class : RcPlain.class;
        field(c);
        local(c);
        direct(c);
        methodParam(c, args.length);
        unresolvedName(c, args[0]);
        reassignedReceiver(c);
        otherReceiver(c);
        unguarded(c);
    }

    /** gson's form: the Method in a private final field set in the constructor. */
    static void field(Class<?> c) throws Exception {
        Constructor<?> k = new RcHelper().canonical(c);
        k.newInstance(new Object[]{1, 2});
        PTAAssert.callsExact(NEW_INSTANCE, POINT);
    }

    /** The Method from a constant lookup in the same method. */
    static void local(Class<?> c) throws Exception {
        Constructor<?> k = canonicalLocal(c);
        k.newInstance(new Object[]{1, 2});
        PTAAssert.callsExact(NEW_INSTANCE, POINT);
    }

    static Constructor<?> canonicalLocal(Class<?> raw) throws Exception {
        Method components = Class.class.getMethod("getRecordComponents");
        Object[] comps = (Object[]) components.invoke(raw);
        Class<?>[] types = new Class<?>[comps.length];
        for (int i = 0; i < types.length; i++) {
            types[i] = int.class;
        }
        return raw.getDeclaredConstructor(types);
    }

    /** getRecordComponents called directly. */
    static void direct(Class<?> c) throws Exception {
        Constructor<?> k = canonicalDirect(c);
        k.newInstance(new Object[]{1, 2});
        PTAAssert.callsExact(NEW_INSTANCE, POINT);
    }

    static Constructor<?> canonicalDirect(Class<?> raw) throws Exception {
        RecordComponent[] comps = raw.getRecordComponents();
        Class<?>[] types = new Class<?>[comps.length];
        for (int i = 0; i < types.length; i++) {
            types[i] = int.class;
        }
        return raw.getDeclaredConstructor(types);
    }

    /** A Method parameter is not proven getRecordComponents: both stay. */
    static void methodParam(Class<?> c, int n) throws Exception {
        Method m = n > 1 ? Class.class.getMethod("getRecordComponents")
                : Class.class.getMethod("getDeclaredFields");
        Constructor<?> k = canonicalParam(c, m);
        k.newInstance(new Object[]{1, 2});
        PTAAssert.callsExact(NEW_INSTANCE, POINT, PLAIN);
    }

    static Constructor<?> canonicalParam(Class<?> raw, Method components) throws Exception {
        Object[] comps = (Object[]) components.invoke(raw);
        Class<?>[] types = new Class<?>[comps.length];
        for (int i = 0; i < types.length; i++) {
            types[i] = int.class;
        }
        return raw.getDeclaredConstructor(types);
    }

    /** A Method of a name the analysis does not know (no Method object at all): both stay. */
    static void unresolvedName(Class<?> c, String name) throws Exception {
        Constructor<?> k = canonicalNamed(c, name);
        k.newInstance(new Object[]{1, 2});
        PTAAssert.callsExact(NEW_INSTANCE, POINT, PLAIN);
    }

    static Constructor<?> canonicalNamed(Class<?> raw, String name) throws Exception {
        Method components = Class.class.getMethod(name);
        Object[] comps = (Object[]) components.invoke(raw);
        Class<?>[] types = new Class<?>[comps.length];
        for (int i = 0; i < types.length; i++) {
            types[i] = int.class;
        }
        return raw.getDeclaredConstructor(types);
    }

    /** A receiver the method assigns: both stay. */
    static void reassignedReceiver(Class<?> c) throws Exception {
        Constructor<?> k = canonicalReassigned(c);
        k.newInstance(new Object[]{1, 2});
        PTAAssert.callsExact(NEW_INSTANCE, POINT, PLAIN);
    }

    static Constructor<?> canonicalReassigned(Class<?> raw) throws Exception {
        RecordComponent[] comps = raw.getRecordComponents();
        if (comps.length > 1) {
            raw = RcPlain.class;
        }
        Class<?>[] types = new Class<?>[comps.length];
        for (int i = 0; i < types.length; i++) {
            types[i] = int.class;
        }
        return raw.getDeclaredConstructor(types);
    }

    /** The components of another class: both stay. */
    static void otherReceiver(Class<?> c) throws Exception {
        Constructor<?> k = canonicalOther(c, RcPoint.class);
        k.newInstance(new Object[]{1, 2});
        PTAAssert.callsExact(NEW_INSTANCE, POINT, PLAIN);
    }

    static Constructor<?> canonicalOther(Class<?> raw, Class<?> other) throws Exception {
        Method components = Class.class.getMethod("getRecordComponents");
        Object[] comps = (Object[]) components.invoke(other);
        Class<?>[] types = new Class<?>[comps.length];
        for (int i = 0; i < types.length; i++) {
            types[i] = int.class;
        }
        return raw.getDeclaredConstructor(types);
    }

    /** A lookup outside the shape: both stay. */
    static void unguarded(Class<?> c) throws Exception {
        Constructor<?> k = c.getDeclaredConstructor(int.class, int.class);
        k.newInstance(new Object[]{1, 2});
        PTAAssert.callsExact(NEW_INSTANCE, POINT, PLAIN);
    }
}

class RcHelper {

    private final Method components;

    RcHelper() throws NoSuchMethodException {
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

record RcPoint(int x, int y) {
}

class RcPlain {

    final int a;

    final int b;

    RcPlain(int a, int b) {
        this.a = a;
        this.b = b;
    }
}
