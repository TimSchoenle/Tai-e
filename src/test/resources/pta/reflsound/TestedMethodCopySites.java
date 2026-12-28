import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.reflect.Method;

/**
 * Method.invoke on methods that a copy under a name test put into a private
 * static final field, as log4j's SerializationUtil does.
 */
public class TestedMethodCopySites {

    @Retention(RetentionPolicy.RUNTIME)
    @interface Key {
    }

    static class Target {
        @Key
        static void first() {
        }

        static void second() {
        }

        static void third() {
        }
    }

    static class ElseIf {
        private static final Method FIRST;
        private static final Method SECOND;

        static {
            Method first = null;
            Method second = null;
            for (Method m : Target.class.getDeclaredMethods()) {
                if (m.getName().equals("first")) {
                    first = m;
                } else if (m.getName().equals("second")) {
                    second = m;
                }
            }
            FIRST = first;
            SECOND = second;
        }
    }

    /** The test asks for the annotation itself. */
    static class Found {
        private static final Method KEYED;

        static {
            Method keyed = null;
            for (Method m : Target.class.getDeclaredMethods()) {
                if (m.getAnnotation(Key.class) != null) {
                    keyed = m;
                }
            }
            KEYED = keyed;
        }
    }

    /** The same field, written by an untested copy too. */
    static class AlsoUntested {
        private static final Method ANY;

        static {
            Method any = null;
            for (Method m : Target.class.getDeclaredMethods()) {
                if (m.getName().equals("first")) {
                    any = m;
                } else {
                    any = m;
                }
            }
            ANY = any;
        }
    }

    /** Two tested copies between the same variables. */
    static class TwoNames {
        private static final Method EITHER;

        static {
            Method either = null;
            for (Method m : Target.class.getDeclaredMethods()) {
                if (m.getName().equals("first")) {
                    either = m;
                }
                if (m.getName().equals("second")) {
                    either = m;
                }
            }
            EITHER = either;
        }
    }

    /**
     * The variable changes between the test and the copy. Its use after the
     * branch keeps both values in one variable of the IR.
     */
    static class Changed {
        private static final Method LATER;

        static {
            Method later = null;
            Method[] all = Target.class.getDeclaredMethods();
            for (int i = 0; i + 1 < all.length; i++) {
                Method m = all[i];
                if (m.getName().equals("first")) {
                    m = all[i + 1];
                    later = m;
                }
                m.getName();
            }
            LATER = later;
        }
    }

    /** The copy is also reached past the test. */
    static class Joined {
        private static final Method PAST;

        static {
            Method past = null;
            for (Method m : Target.class.getDeclaredMethods()) {
                if (m.getName().equals("first") || m.getParameterCount() == 0) {
                    past = m;
                }
            }
            PAST = past;
        }
    }

    static void elseIfFirst() throws Exception {
        ElseIf.FIRST.invoke(null);
    }

    static void elseIfSecond() throws Exception {
        ElseIf.SECOND.invoke(null);
    }

    static void found() throws Exception {
        Found.KEYED.invoke(null);
    }

    static void alsoUntested() throws Exception {
        AlsoUntested.ANY.invoke(null);
    }

    static void twoNames() throws Exception {
        TwoNames.EITHER.invoke(null);
    }

    static void changed() throws Exception {
        Changed.LATER.invoke(null);
    }

    static void joined() throws Exception {
        Joined.PAST.invoke(null);
    }

    public static void main(String[] args) throws Exception {
        elseIfFirst();
        elseIfSecond();
        found();
        alsoUntested();
        twoNames();
        changed();
        joined();
    }
}
