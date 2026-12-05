/**
 * Class.forName without a module, and ClassLoader.loadClass, with
 * distinguish-string-constants:reflection of a constant that is only the
 * name of a method of the world, and of one that is the name of a class.
 */
public class ForNameOutside {

    public static void main(String[] args) throws Exception {
        ClassLoader loader = ForNameOutside.class.getClassLoader();
        memberByName();
        memberByLoader();
        memberByLoadClass(loader);
        knownByName();
        knownByLoader();
        knownByLoadClass(loader);
    }

    static void fnMemberOnly() {
    }

    static Class<?> memberByName() throws Exception {
        return Class.forName("fnMemberOnly");
    }

    static Class<?> memberByLoader() throws Exception {
        return Class.forName("fnMemberOnly", false, null);
    }

    static Class<?> memberByLoadClass(ClassLoader loader) throws Exception {
        return loader.loadClass("fnMemberOnly");
    }

    static Class<?> knownByName() throws Exception {
        return Class.forName("FnKnown");
    }

    static Class<?> knownByLoader() throws Exception {
        return Class.forName("FnKnown", false, null);
    }

    static Class<?> knownByLoadClass(ClassLoader loader) throws Exception {
        return loader.loadClass("FnKnown");
    }
}

class FnKnown {
}
