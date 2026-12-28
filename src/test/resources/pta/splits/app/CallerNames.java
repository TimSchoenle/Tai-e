import java.util.function.Supplier;

class CallerNames {

    static class First {
        static void define() {
            CallerNames.callerClass().getName();
        }
    }

    /** Its static initialiser asks: no code calls it. */
    static class Initialised {
        static Class<?> asked;

        static {
            try {
                asked = Class.forName(Thread.currentThread().getStackTrace()[2].getClassName());
            } catch (ClassNotFoundException e) {
                asked = null;
            }
        }
    }

    /** An instance method: a library may call it through a supertype. */
    Class<?> byInstance() {
        try {
            return Class.forName(Thread.currentThread().getStackTrace()[2].getClassName());
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    static class Second {
        static void define() {
            CallerNames.callerClass().getName();
        }
    }

    /** Frame 0 is getStackTrace, frame 1 this method, frame 2 its caller. */
    static Class<?> callerClass() {
        try {
            return Class.forName(Thread.currentThread().getStackTrace()[2].getClassName());
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    /** Not the caller: this method itself. */
    static Class<?> itself() {
        try {
            return Class.forName(Thread.currentThread().getStackTrace()[1].getClassName());
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    static Class<?> callerByFunction() {
        try {
            return Class.forName(Thread.currentThread().getStackTrace()[2].getClassName());
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    /** The entry has a caller here, and another one that no code shows. */
    public static void main(String[] args) throws ClassNotFoundException {
        if (args.length > 1) {
            main(new String[1]);
            Initialised.asked = Class.forName(Thread.currentThread().getStackTrace()[2].getClassName());
        }
        new CallerNames().byInstance();
        Initialised.asked = null;
        First.define();
        Second.define();
        itself().getName();
        Supplier<Class<?>> asked = CallerNames::callerByFunction;
        asked.get();
        LibraryNames.define();
    }
}
