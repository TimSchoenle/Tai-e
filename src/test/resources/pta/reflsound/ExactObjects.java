import java.lang.reflect.Method;

/**
 * Option reflection-getters-exact-objects: the member arrays of classes whose
 * constant getClass() gave. The array of the JDK body is shared by all calls,
 * as in GetterReturns, and holds the method of EoOther.
 */
public class ExactObjects {

    static Object byClass;

    static Object byConstructor;

    static Object merged;

    static Object open;

    static Object openLater;

    static Object lambda;

    static Class<?> seen;

    public static void main(String[] args) throws Exception {
        Method[] first = EoFirst.class.getDeclaredMethods();
        first[0] = EoOther.class.getDeclaredMethod("other");

        byClass = EoByClass.class.getDeclaredMethods();
        seen = EoByClass.class.newInstance().getClass();

        byConstructor = EoByConstructor.class.getDeclaredMethods();
        seen = EoByConstructor.class.getDeclaredConstructor().newInstance().getClass();

        merged = EoError.class.getDeclaredMethods();
        seen = new EoError().getClass();

        Class<?> unknown = Class.forName(new String("EoUnknown"));
        open = EoOpen.class.getDeclaredMethods();
        EoOpen made = (EoOpen) unknown.newInstance();
        seen = made.getClass();

        openLater = EoLater.class.getDeclaredMethods();
        EoLater one = (EoLater) later(EoLater.class).newInstance();
        // the unknown class comes from a body that only the answer of getClass() reaches
        Class<?> answered = one.getClass();
        ((EoLater) answered.newInstance()).bringTheUnknown();

        lambda = Runnable.class.getDeclaredMethods();
        Runnable r = () -> {
        };
        seen = r.getClass();
    }

    static Class<?> later;

    static Class<?> later(Class<?> known) {
        return later == null ? known : later;
    }
}

class EoFirst {
    void first() {
    }
}

class EoOther {
    void other() {
    }
}

class EoByClass {
    void byClass() {
    }
}

class EoByConstructor {
    void byConstructor() {
    }
}

class EoError extends RuntimeException {
    void error() {
    }
}

class EoOpen {
    void open() {
    }
}

class EoLater {
    void bringTheUnknown() throws ClassNotFoundException {
        ExactObjects.later = Class.forName(new String("EoUnknown"));
    }
}
