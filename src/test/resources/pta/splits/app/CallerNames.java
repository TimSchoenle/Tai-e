import java.util.function.Supplier;

class CallerNames {

    static class First {
        static void define() {
            CallerNames.callerClass().getName();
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

    public static void main(String[] args) {
        First.define();
        Second.define();
        itself().getName();
        Supplier<Class<?>> asked = CallerNames::callerByFunction;
        asked.get();
        LibraryNames.define();
    }
}
