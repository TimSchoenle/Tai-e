import java.lang.reflect.Constructor;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;

/**
 * Method.invoke and Constructor.newInstance wrap every throwable of their
 * target in a new InvocationTargetException (JDK 25
 * DirectMethodHandleAccessor#invoke, DirectConstructorHandleAccessor#newInstance:
 * handler of Throwable around the target call); Class.newInstance rethrows
 * the target's own throwable.
 */
public class ReflectiveWrap {

    public static void main(String[] args) throws Exception {
        invokeCaught();
        invokeError();
        newInstanceCaught();
        rawNotCaught();
        classNewInstanceRaw();
    }

    static void invokeCaught() throws Exception {
        Method m = ReflectiveWrap.class.getDeclaredMethod("failing");
        try {
            m.invoke(null);
        } catch (InvocationTargetException e) {
            use(e.getCause());
            use(e.getTargetException());
        }
    }

    static void invokeError() throws Exception {
        Method m = ReflectiveWrap.class.getDeclaredMethod("erroring");
        try {
            try {
                m.invoke(null);
            } catch (Error e) {
                use(e.getCause());
            }
        } catch (InvocationTargetException e) {
            use(e.getCause());
        }
    }

    static void newInstanceCaught() throws Exception {
        Constructor<?> c = WrapCtorTarget.class.getDeclaredConstructor();
        try {
            c.newInstance();
        } catch (InvocationTargetException e) {
            use(e.getCause());
        }
    }

    static void rawNotCaught() throws Exception {
        Method m = ReflectiveWrap.class.getDeclaredMethod("rawFailing");
        try {
            m.invoke(null);
        } catch (RawFailure e) {
            use(e.getCause());
        }
    }

    static void classNewInstanceRaw() throws Exception {
        try {
            RawCtorTarget.class.newInstance();
        } catch (RawCtorFailure e) {
            use(e.getCause());
        }
    }

    static void failing() {
        throw new WrapFailure();
    }

    static void erroring() {
        throw new WrapError();
    }

    static void rawFailing() {
        throw new RawFailure();
    }

    static void use(Throwable t) {
    }
}

class WrapFailure extends RuntimeException {
}

class WrapError extends Error {
}

class CtorFailure extends RuntimeException {
}

class RawFailure extends RuntimeException {
}

class RawCtorFailure extends RuntimeException {
}

class WrapCtorTarget {

    WrapCtorTarget() {
        throw new CtorFailure();
    }
}

class RawCtorTarget {

    RawCtorTarget() {
        throw new RawCtorFailure();
    }
}
