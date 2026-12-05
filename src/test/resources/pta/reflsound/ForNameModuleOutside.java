/**
 * Class.forName(Module, String) with distinguish-string-constants:reflection
 * of names of no class of the world, and of one that is.
 */
public class ForNameModuleOutside {

    public static void main(String[] args) {
        memberName();
        outside();
        known();
    }

    static void fmMemberOnly() {
    }

    static void memberName() {
        Class<?> c = Class.forName(ForNameModuleOutside.class.getModule(), "fmMemberOnly");
        use(c);
    }

    static void outside() {
        Class<?> c = Class.forName(ForNameModuleOutside.class.getModule(), "outside.world.FmNowhere");
        use(c);
    }

    static void known() {
        Class<?> c = Class.forName(ForNameModuleOutside.class.getModule(), "FmKnown");
        use(c);
    }

    static void use(Class<?> c) {
    }
}

class FmKnown {
}
