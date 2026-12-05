/**
 * Compiled by the test, which then deletes FmPhantom.class.
 */
public class ForNameModulePhantom {

    /**
     * Never called. Makes both classes classes of the world: the closed
     * world takes only the classes the program refers to.
     */
    static Class<?>[] referred() {
        return new Class<?>[]{FmPhantom.class, FmPresent.class};
    }

    public static void main(String[] args) {
        missing();
        present();
    }

    static void missing() {
        Class<?> c = Class.forName(ForNameModulePhantom.class.getModule(), "FmPhantom");
        use(c);
    }

    static void present() {
        Class<?> c = Class.forName(ForNameModulePhantom.class.getModule(), "FmPresent");
        use(c);
    }

    static void use(Class<?> c) {
    }
}

class FmPhantom {
}

class FmPresent {
}
