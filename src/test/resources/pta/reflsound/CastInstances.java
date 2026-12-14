import java.lang.reflect.Constructor;

/**
 * Objects of a class whose name is built at run time, used through a cast
 * (option reflection-unresolved-cast-instances).
 */
class CastInstances {

    static String suffix;

    static Object sink;

    public static void main(String[] args) throws Exception {
        suffix = args[0];
        viaConstructor().run();
        viaConstructor().run();
        withLocals().run();
        viaClass().run();
        publicConstructor().run();
        withArgument().run();
        knownName().run();
        openArguments(args.length > 2 ? new Object[0] : null).run();
        either(args.length > 3).run();
        sink = twoCalls();
        sink = arrayCast();
        sink = twoLookups();
        sink = returned();
        sink = twoTypes();
        sink = tested();
        sink = fromParameter(unknown().getDeclaredConstructor());
        sink = twoDefinitions(args.length > 1);
        sink = wide();
        discarded();
    }

    static Class<?> unknown() throws Exception {
        return Class.forName(new StringBuilder().append("CastInstances$").append(suffix).toString());
    }

    static Backend viaConstructor() throws Exception {
        return (Backend) unknown().getDeclaredConstructor().newInstance();
    }

    static Backend withLocals() throws Exception {
        Constructor<?> constructor = unknown().getDeclaredConstructor(new Class<?>[0]);
        constructor.setAccessible(true);
        Object made = constructor.newInstance(new Object[0]);
        Object copy = made;
        return (Backend) copy;
    }

    @SuppressWarnings("deprecation")
    static Backend viaClass() throws Exception {
        return (Backend) unknown().newInstance();
    }

    static Backend publicConstructor() throws Exception {
        return (Backend) unknown().getConstructor().newInstance();
    }

    static Backend withArgument() throws Exception {
        return (Backend) unknown().getDeclaredConstructor(String.class).newInstance("text");
    }

    static Backend openArguments(Object[] arguments) throws Exception {
        return (Backend) unknown().getDeclaredConstructor().newInstance(arguments);
    }

    static Backend knownName() throws Exception {
        return (Backend) Class.forName("CastInstances$First").getDeclaredConstructor().newInstance();
    }

    static Backend either(boolean known) throws Exception {
        Class<?> type = known ? Class.forName("CastInstances$First") : unknown();
        return (Backend) type.getDeclaredConstructor().newInstance();
    }

    static Object twoCalls() throws Exception {
        Constructor<?> constructor = unknown().getDeclaredConstructor();
        sink = constructor.newInstance();
        return (Backend) constructor.newInstance();
    }

    static Object twoLookups() throws Exception {
        sink = unknown().getDeclaredConstructor();
        Constructor<?> known = Class.forName("CastInstances$First").getDeclaredConstructor();
        return (Backend) known.newInstance();
    }

    static Object arrayCast() throws Exception {
        return (Backend[]) unknown().getDeclaredConstructor().newInstance();
    }

    static Object returned() throws Exception {
        return unknown().getDeclaredConstructor().newInstance();
    }

    static Object twoTypes() throws Exception {
        Object made = unknown().getDeclaredConstructor().newInstance();
        return suffix == null ? (Backend) made : (Wide) made;
    }

    static Object tested() throws Exception {
        Object made = unknown().getDeclaredConstructor().newInstance();
        return made instanceof Wide ? null : (Backend) made;
    }

    static Backend fromParameter(Constructor<?> constructor) throws Exception {
        return (Backend) constructor.newInstance();
    }

    static Backend twoDefinitions(boolean declared) throws Exception {
        Constructor<?> constructor;
        if (declared) {
            constructor = unknown().getDeclaredConstructor();
        } else {
            constructor = unknown().getConstructor();
        }
        return (Backend) constructor.newInstance();
    }

    static Wide wide() throws Exception {
        return (Wide) unknown().getDeclaredConstructor().newInstance();
    }

    static void discarded() throws Exception {
        unknown().getDeclaredConstructor().newInstance();
    }

    interface Backend {
        void run();
    }

    static class First implements Backend {
        First() {
        }

        public void run() {
        }
    }

    static class Second extends First {
        static {
            secondInitialized();
        }

        public Second() {
        }

        static void secondInitialized() {
        }

        @Override
        public void run() {
        }
    }

    abstract static class Unfinished implements Backend {
        Unfinished() {
        }
    }

    static class Named implements Backend {
        Named(String name) {
        }

        public void run() {
        }
    }

    static class Stranger {
        Stranger() {
        }
    }

    interface Wide {
    }

    static class Wide1 implements Wide {
    }

    static class Wide2 implements Wide {
    }

    static class Wide3 implements Wide {
    }
}
