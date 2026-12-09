import java.lang.invoke.MethodHandles;
import java.lang.reflect.Constructor;

/**
 * Option reflection-hidden-constructors. HiddenClassTestPlugin puts the Class
 * object of Victim into every lookupClass() result, as the client's analysis
 * does; only the newInstance on a constructor of the hidden class just
 * defined (chained as lwjgl FFM#generate, or through locals) loses its
 * targets; a Lookup from in(), a twice-defined constructor variable (hidden
 * definition first or last) and a constructor parameter keep theirs.
 */
public class HiddenCtor {

    public static void main(String[] args) throws Exception {
        MethodHandles.Lookup lookup = MethodHandles.lookup();
        byte[] bytes = new byte[0];
        chained(lookup, bytes);
        withLocals(lookup, bytes);
        fromIn(lookup);
        twoDefinitions(lookup, bytes, args.length > 0);
        hiddenLast(lookup, bytes, args.length > 0);
        Constructor<?> k = Victim.class.getDeclaredConstructor();
        fromParameter(k);
    }

    static Object chained(MethodHandles.Lookup lookup, byte[] bytes) throws Exception {
        return lookup.defineHiddenClassWithClassData(bytes, null, false)
                .lookupClass().getDeclaredConstructor().newInstance();
    }

    static Object withLocals(MethodHandles.Lookup lookup, byte[] bytes) throws Exception {
        MethodHandles.Lookup hidden = lookup.defineHiddenClass(bytes, true);
        Class<?> c = hidden.lookupClass();
        Constructor<?> k = c.getConstructor();
        Constructor<?> same = k;
        return same.newInstance();
    }

    static Object fromIn(MethodHandles.Lookup lookup) throws Exception {
        return lookup.in(HiddenCtor.class).lookupClass().getDeclaredConstructor().newInstance();
    }

    static Object twoDefinitions(MethodHandles.Lookup lookup, byte[] bytes, boolean other) throws Exception {
        Constructor<?> k = lookup.defineHiddenClass(bytes, true).lookupClass().getDeclaredConstructor();
        if (other) {
            k = lookup.in(HiddenCtor.class).lookupClass().getDeclaredConstructor();
        }
        return k.newInstance();
    }

    static Object hiddenLast(MethodHandles.Lookup lookup, byte[] bytes, boolean other) throws Exception {
        Constructor<?> k = lookup.in(HiddenCtor.class).lookupClass().getDeclaredConstructor();
        if (other) {
            k = lookup.defineHiddenClass(bytes, true).lookupClass().getDeclaredConstructor();
        }
        return k.newInstance();
    }

    static Object fromParameter(Constructor<?> k) throws Exception {
        return k.newInstance();
    }

    public static class Victim {
        public Victim() {
        }
    }
}
