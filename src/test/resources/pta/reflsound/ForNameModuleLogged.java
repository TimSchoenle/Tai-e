/**
 * A Class.forName(Module, String) call in the reflection log
 * (ForNameModuleLogged.log) takes its target from the log only.
 */
public class ForNameModuleLogged {

    public static void main(String[] args) throws Exception {
        logged();
        loggedUnknown();
    }

    /** A name of no class: the logged call is not reported as one on an unknown class. */
    static void loggedUnknown() throws Exception {
        Class<?> c = Class.forName(ForNameModuleLogged.class.getModule(), "FmNowhere");
        c.newInstance();
    }

    static void logged() throws Exception {
        Class<?> c = Class.forName(ForNameModuleLogged.class.getModule(), "FmNotLogged");
        PTAAssert.sizeEquals(1, c);
        c.newInstance();
        PTAAssert.calls("<FmLogged: void <init>()>");
    }
}

class FmLogged {
}

class FmNotLogged {
}
