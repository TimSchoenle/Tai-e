import java.io.Serializable;

/**
 * A lambda cast to a second interface, and one that is not.
 */
class LambdaAdded {

    public static void main(String[] args) {
        run((Runnable & Serializable) () -> {
        });
        run(() -> {
        });
    }

    static void run(Runnable runnable) {
        runnable.run();
    }
}
