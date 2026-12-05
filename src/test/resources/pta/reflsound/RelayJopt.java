import java.lang.reflect.Method;

/**
 * Uses the stand-in of jopt-simple's joptsimple.internal.Reflection (in this
 * directory), and calls its relay reflectively with another Method object,
 * which S118-P1 rules out for the real library and which stands here for the
 * analysis' pollution. The nested classes have other shapes.
 */
public class RelayJopt {

    public static void main(String[] args) throws Exception {
        joptsimple.internal.Reflection.findConverter(Num.class).convert("1");
        Method relay = joptsimple.internal.Reflection.class.getMethod("invoke", Method.class, Object[].class);
        relay.invoke(null, new Object[]{RelayJopt.class.getMethod("leak"), new Object[0]});
    }

    public static void leak() {
    }

    public static final class Num {

        public static Num valueOf(String text) {
            return new Num();
        }
    }

    /**
     * Its field is not final.
     */
    public static final class ReflectionOpen {

        public static Object invoke(Method method, Object... args) throws Exception {
            return method.invoke(null, args);
        }

        static ConverterOpen make(Class<?> clazz) throws NoSuchMethodException {
            return new ConverterOpen(clazz.getMethod("valueOf", String.class));
        }
    }

    static final class ConverterOpen {

        private Method method;

        ConverterOpen(Method method) {
            this.method = method;
        }

        Object convert(String value) throws Exception {
            return ReflectionOpen.invoke(method, value);
        }
    }

    /**
     * Its field is written twice.
     */
    public static final class ReflectionTwice {

        public static Object invoke(Method method, Object... args) throws Exception {
            return method.invoke(null, args);
        }

        static ConverterTwice make(Class<?> clazz) throws NoSuchMethodException {
            return new ConverterTwice(clazz.getMethod("valueOf", String.class));
        }
    }

    static final class ConverterTwice {

        private final Method method;

        ConverterTwice(Method method) {
            this.method = method;
        }

        ConverterTwice(Method method, int unused) {
            this.method = method;
        }

        Object convert(String value) throws Exception {
            return ReflectionTwice.invoke(method, value);
        }
    }

    /**
     * Its converter is Serializable: deserialization makes one without its
     * constructor.
     */
    public static final class ReflectionSerial {

        public static Object invoke(Method method, Object... args) throws Exception {
            return method.invoke(null, args);
        }

        static ConverterSerial make(Class<?> clazz) throws NoSuchMethodException {
            return new ConverterSerial(clazz.getMethod("valueOf", String.class));
        }
    }

    static final class ConverterSerial implements java.io.Serializable {

        private final transient Method method;

        ConverterSerial(Method method) {
            this.method = method;
        }

        Object convert(String value) throws Exception {
            return ReflectionSerial.invoke(method, value);
        }
    }

    /**
     * Its constructor gets a method looked up by a name that is not constant.
     */
    public static final class ReflectionNamed {

        public static Object invoke(Method method, Object... args) throws Exception {
            return method.invoke(null, args);
        }

        static ConverterNamed make(Class<?> clazz, String name) throws NoSuchMethodException {
            return new ConverterNamed(clazz.getMethod(name, String.class));
        }
    }

    static final class ConverterNamed {

        private final Method method;

        ConverterNamed(Method method) {
            this.method = method;
        }

        Object convert(String value) throws Exception {
            return ReflectionNamed.invoke(method, value);
        }
    }

    /**
     * Its relay is called twice in the package, both times from the
     * converter, once with this.method and once with any Method object.
     */
    public static final class ReflectionCalledByConverter {

        public static Object invoke(Method method, Object... args) throws Exception {
            return method.invoke(null, args);
        }

        static ConverterCalledByConverter make(Class<?> clazz) throws NoSuchMethodException {
            return new ConverterCalledByConverter(clazz.getMethod("valueOf", String.class));
        }
    }

    static final class ConverterCalledByConverter {

        private final Method method;

        ConverterCalledByConverter(Method method) {
            this.method = method;
        }

        Object convert(String value) throws Exception {
            return ReflectionCalledByConverter.invoke(method, value);
        }

        static Object direct(Method any) throws Exception {
            return ReflectionCalledByConverter.invoke(any);
        }
    }

    /**
     * Its relay is called twice in the package.
     */
    public static final class ReflectionCalled {

        public static Object invoke(Method method, Object... args) throws Exception {
            return method.invoke(null, args);
        }

        static Object direct(Method method) throws Exception {
            return invoke(method);
        }

        static ConverterCalled make(Class<?> clazz) throws NoSuchMethodException {
            return new ConverterCalled(clazz.getMethod("valueOf", String.class));
        }
    }

    static final class ConverterCalled {

        private final Method method;

        ConverterCalled(Method method) {
            this.method = method;
        }

        Object convert(String value) throws Exception {
            return ReflectionCalled.invoke(method, value);
        }
    }
}
