/**
 * Class.forName(Module, String) with distinguish-string-constants:reflection:
 * a string that names no class or member is the merged constant, which
 * may name any class, and a class name is still found.
 */
public class ForNameModuleMerged {

    public static void main(String[] args) throws Exception {
        merged();
        distinguished();
    }

    static void merged() {
        String name = "no class or member";
        PTAAssert.sizeEquals(1, name);
        Class<?> c = Class.forName(ForNameModuleMerged.class.getModule(), name);
        use(c);
    }

    /** Keeps a result that is not used otherwise: the IR drops an unused one. */
    static void use(Class<?> c) {
    }

    static void distinguished() {
        Class<?> c = Class.forName(ForNameModuleMerged.class.getModule(), "FmNamed");
        PTAAssert.sizeEquals(1, c);
    }
}

class FmNamed {
}
