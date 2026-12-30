import java.lang.reflect.Constructor;
import java.lang.reflect.Method;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Supplier;

/**
 * Methods and constructors found as the ones around a class (test
 * ClassObjTest). What runs records its name.
 */
public class Enclosed {

    public static final Set<String> SEEN = new TreeSet<>();

    public static void hit(String name) {
        SEEN.add(name);
    }

    public static void main(String[] args) throws Exception {
        askMethod(aroundLocal(true, 0));
        askMethod(aroundAnonymous(true));
        askMethod(new Enclosed().aroundOwn(true));
        askMethod(inLambda());
        askMethod(FIELD);
        askMethod(Member.class);
        askConstructor(new Built(1).made);
        askConstructor(aroundAnonymous(true));
        asked(aroundReference(true));
    }

    static void askMethod(Class<?> local) throws Exception {
        Method around = local.getEnclosingMethod();
        if (around != null && around.getName().startsWith("around")) {
            Object self = around.getName().equals("aroundOwn") ? new Enclosed() : null;
            around.invoke(self, around.getParameterCount() == 1 ? new Object[]{false} : new Object[]{false, 1L});
        }
    }

    static void askConstructor(Class<?> local) throws Exception {
        Constructor<?> around = local.getEnclosingConstructor();
        if (around != null) {
            around.newInstance("again");
        }
    }

    static Class<?> aroundLocal(boolean first, long wide) {
        class Local {
        }
        if (!first) {
            hit("local");
            ranByLocal();
        }
        return Local.class;
    }

    static void ranByLocal() {
        hit("behindLocal");
    }

    /**
     * Has the name, but not the parameters, of the method around Local.
     */
    static void aroundLocal(String other) {
        hit("neverOther");
    }

    static Class<?> aroundAnonymous(boolean first) {
        if (!first) {
            hit("anonymous");
        }
        return new Object() {
        }.getClass();
    }

    Class<?> aroundOwn(boolean first) {
        if (!first) {
            hit("own");
        }
        return new Object() {
        }.getClass();
    }

    static Class<?> aroundReference(boolean first) {
        if (!first) {
            hit("reference");
        }
        return new Object() {
        }.getClass();
    }

    static void asked(Class<?> local) throws Exception {
        Supplier<Method> around = local::getEnclosingMethod;
        around.get().invoke(null, false);
    }

    static Class<?> inLambda() {
        Supplier<Object> made = () -> new Object() {
        };
        return made.get().getClass();
    }

    static final Class<?> FIELD = new Object() {
    }.getClass();

    static class Member {
    }

    static class Built {

        final Class<?> made;

        Built(int number) {
            made = null == null ? new Built("first").made : null;
        }

        Built(String text) {
            made = new Object() {
            }.getClass();
            if (text.equals("again")) {
                again();
            }
        }

        static void again() {
            hit("constructor");
        }
    }
}
