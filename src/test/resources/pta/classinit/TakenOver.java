/**
 * Calls of methods whose analysis a plugin takes over: they start the classes
 * that declare them.
 */
public class TakenOver {

    static class ByCall {

        static final Object MADE = started("ByCall");

        static void taken() {
            started("body of a taken-over method");
        }
    }

    static class ByConstructor {

        static final Object MADE = started("ByConstructor");

        ByConstructor() {
            started("body of a taken-over constructor");
        }
    }

    static class Uncalled {

        static final Object MADE = started("Uncalled");

        static void taken() {
        }
    }

    public static void main(String[] args) {
        ByCall.taken();
        new ByConstructor();
    }

    static Object started(String name) {
        return new Object();
    }
}
