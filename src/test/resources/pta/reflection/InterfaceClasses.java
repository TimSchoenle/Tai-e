import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.reflect.Method;
import java.util.Set;
import java.util.TreeSet;

/**
 * The class of an object that is known only by an interface, beside the class
 * constant of the interface. Every static method with one parameter of type
 * {@code Object} notes in {@link #SEEN} the methods that arrive there, a
 * method of {@code Object} with its class.
 */
class InterfaceClasses {

    static final Set<String> SEEN = new TreeSet<>();

    static void note(String place, Object value) {
        Method method = (Method) value;
        SEEN.add(place + " " + (method.getDeclaringClass() == Object.class ? "Object#" : "")
                + method.getName());
    }

    interface Face {
        void act();
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Mark {
    }

    @Mark
    static class Marked {
    }

    static class OfLambda {
        public static void main(String[] args) throws Exception {
            Face face = () -> { };
            text(face.getClass().getMethod("toString"));
            own(face.getClass().getMethod("act"));
            for (Method method : face.getClass().getMethods()) {
                every(method);
            }
        }

        static void text(Object o) { note("text", o); }

        static void own(Object o) { note("own", o); }

        static void every(Object o) { note("every", o); }
    }

    static class OfReference {
        static void run() {
        }

        public static void main(String[] args) throws Exception {
            Face face = OfReference::run;
            Method method = face.getClass().getMethod("hashCode");
            hash(method);
            method.invoke(face);
        }

        static void hash(Object o) { note("hash", o); }
    }

    static class OfAnnotation {
        public static void main(String[] args) throws Exception {
            Object mark = Marked.class.getAnnotation(Mark.class);
            text(mark.getClass().getMethod("toString"));
            ofObject(mark.getClass().getMethod("getClass"));
        }

        static void text(Object o) { note("text", o); }

        static void ofObject(Object o) { note("ofObject", o); }
    }

    /** The constant has no method of Object. */
    static class OfConstant {
        public static void main(String[] args) throws Exception {
            for (Method method : Face.class.getMethods()) {
                every(method);
            }
            try {
                text(Face.class.getMethod("toString"));
            } catch (NoSuchMethodException e) {
                own(Face.class.getMethod("act"));
            }
        }

        static void every(Object o) { note("every", o); }

        static void text(Object o) { note("text", o); }

        static void own(Object o) { note("own", o); }
    }

    /** The constant and the class of a lambda in one variable. */
    static class Joined {
        public static void main(String[] args) throws Exception {
            Face face = () -> { };
            for (Class<?> each : new Class<?>[] {Face.class, face.getClass()}) {
                for (Method method : each.getMethods()) {
                    every(method);
                }
                try {
                    text(each.getMethod("toString"));
                } catch (NoSuchMethodException e) {
                    own(each.getMethod("act"));
                }
            }
        }

        static void every(Object o) { note("every", o); }

        static void text(Object o) { note("text", o); }

        static void own(Object o) { note("own", o); }
    }

    public static void main(String[] args) {
    }
}
