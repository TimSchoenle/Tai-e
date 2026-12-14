import java.io.ObjectStreamClass;
import java.lang.reflect.Method;

/**
 * Private fields of type Method; each method named after a field calls it.
 */
class NamedLookupSites {

    private Method inherited;

    private Method twoNames;

    private Method direct;

    private Method parameter;

    private Method changedName;

    private Method enumerated;

    private Method unknownName;

    private Method nestedStore;

    private Method neverStored;

    private Method otherLookup;

    private Method instanceLookup;

    Method notPrivate;

    NamedLookupSites(Class<?> c, NamedLookupSites old, Method m, String s) throws Exception {
        inherited = find(c, "readResolve");
        inherited = old.inherited;
        twoNames = find(c, "one");
        twoNames = s == null ? null : c.getMethod("two");
        direct = c.getDeclaredMethod("direct");
        parameter = find(c, "named");
        parameter = m;
        changedName = changed(c, "named");
        enumerated = oneReturnEnumerated(c, "named");
        unknownName = find(c, s);
        nestedStore = find(c, "named");
        new Nested().store(this, m);
        otherLookup = other("named");
        instanceLookup = instanceFind(c, "named");
        notPrivate = find(c, "named");
    }

    static Method find(Class<?> c, String name) {
        Method found = null;
        Class<?> k = c;
        while (k != null) {
            try {
                found = k.getDeclaredMethod(name);
                break;
            } catch (NoSuchMethodException e) {
                k = k.getSuperclass();
            }
        }
        return found != null && found.getReturnType() == Object.class ? found : null;
    }

    static Method changed(Class<?> c, String name) throws Exception {
        if (c.isInterface()) {
            name = name + "X";
        }
        return c.getDeclaredMethod(name);
    }

    static Method oneReturnEnumerated(Class<?> c, String name) throws Exception {
        if (c.isInterface()) {
            return c.getDeclaredMethods()[0];
        }
        return c.getDeclaredMethod(name);
    }

    static Method other(String name) {
        return new Nested().getDeclaredMethod(name);
    }

    Method instanceFind(Class<?> c, String name) throws Exception {
        return c.getDeclaredMethod(name);
    }

    static class Nested {

        void store(NamedLookupSites sites, Method m) {
            sites.nestedStore = m;
        }

        Method getDeclaredMethod(String name, Class<?>... types) {
            return NamedLookupSites.class.getDeclaredMethods()[0];
        }
    }

    void inherited() throws Exception {
        inherited.invoke(null);
    }

    void twoNames() throws Exception {
        twoNames.invoke(null);
    }

    void direct() throws Exception {
        direct.invoke(null);
    }

    void parameter() throws Exception {
        parameter.invoke(null);
    }

    void changedName() throws Exception {
        changedName.invoke(null);
    }

    void enumerated() throws Exception {
        enumerated.invoke(null);
    }

    void unknownName() throws Exception {
        unknownName.invoke(null);
    }

    void nestedStore() throws Exception {
        nestedStore.invoke(null);
    }

    void neverStored() throws Exception {
        neverStored.invoke(null);
    }

    void neverStoredOrNamed(Class<?> c) throws Exception {
        Method m = c == null ? neverStored : c.getMethod("named");
        m.invoke(null);
    }

    void otherLookup() throws Exception {
        otherLookup.invoke(null);
    }

    void instanceLookup() throws Exception {
        instanceLookup.invoke(null);
    }

    void notPrivate() throws Exception {
        notPrivate.invoke(null);
    }

    public static void main(String[] args) throws Exception {
        ObjectStreamClass.lookup(NamedLookupSites.class);
        new NamedLookupSites(null, null, null, null).inherited();
    }
}
