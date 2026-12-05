/**
 * Class.forName(Module, String): the class is named by argument 1 and the
 * module is ignored. The modules come from calls whose bodies are not
 * analysed (only-app), so their points-to sets are empty.
 */
public class ForNameModule {

    static String field;

    public static void main(String[] args) throws Exception {
        unusedResult();
        viaHelper();
        foreignModule();
        constantName();
        absentName();
        flowingThroughField();
        flowingName(args.length > 0);
    }

    static void constantName() throws Exception {
        Class<?> c = Class.forName(ForNameModule.class.getModule(), "FmConstant");
        PTAAssert.sizeEquals(1, c);
        PTAAssert.reachable("<FmConstant: void <clinit>()>");
        Object o = c.newInstance();
        PTAAssert.calls("<FmConstant: void <init>()>");
        PTAAssert.hasInstanceOf(o, "FmConstant");
    }

    static void flowingName(boolean first) throws Exception {
        String name = first ? "FmFlowA" : "FmFlowB";
        Class<?> c = Class.forName(ForNameModule.class.getModule(), name);
        PTAAssert.sizeEquals(2, c);
        c.newInstance();
        PTAAssert.calls("<FmFlowA: void <init>()>", "<FmFlowB: void <init>()>");
        // the same class objects as the overload without a module
        Class<?> byName = Class.forName(name);
        PTAAssert.equals(c, byName);
    }

    static void flowingThroughField() throws Exception {
        field = "FmField";
        Class<?> c = Class.forName(ForNameModule.class.getModule(), field);
        PTAAssert.sizeEquals(1, c);
        c.newInstance();
        PTAAssert.calls("<FmField: void <init>()>");
    }

    /** At run time this answers null: the module is ignored, a superset. */
    static void foreignModule() {
        Class<?> c = Class.forName(Object.class.getModule(), "FmForeign");
        PTAAssert.sizeEquals(1, c);
    }

    /** The JVM does not initialize the class, the model does: a superset. */
    static void unusedResult() {
        Class.forName(ForNameModule.class.getModule(), "FmUnused");
        PTAAssert.reachable("<FmUnused: void <clinit>()>");
    }

    /** The unknown class, with string-constant inference and with Solar. */
    static void absentName() {
        Class<?> c = Class.forName(ForNameModule.class.getModule(), "FmAbsent");
        use(c);
    }

    /** Keeps a result that is not used otherwise: the IR drops an unused one. */
    static void use(Class<?> c) {
    }

    static void viaHelper() throws Exception {
        Object a = lookup(ForNameModule.class.getModule(), "FmHelperA").newInstance();
        PTAAssert.hasInstanceOf(a, "FmHelperA");
        Object b = lookup(ForNameModule.class.getModule(), "FmHelperB").newInstance();
        PTAAssert.hasInstanceOf(b, "FmHelperB");
        // again: with call-site contexts each class is found in two contexts
        lookup(ForNameModule.class.getModule(), "FmHelperA").newInstance();
        lookup(ForNameModule.class.getModule(), "FmHelperB").newInstance();
    }

    static Class<?> lookup(Module module, String name) {
        return Class.forName(module, name);
    }
}

class FmConstant {
    static Object mark = new Object();
}

class FmFlowA {
}

class FmFlowB {
}

class FmField {
}

class FmForeign {
}

class FmUnused {
    static Object mark = new Object();
}

class FmHelperA {
}

class FmHelperB {
}
