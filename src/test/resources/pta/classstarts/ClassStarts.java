import java.io.IOException;
import java.io.ObjectStreamClass;
import java.io.Serializable;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.InvocationHandler;
import java.lang.reflect.Method;
import java.lang.reflect.Proxy;
import java.util.EnumSet;

/**
 * Classes whose start fails, one for each place that may start a class, and a
 * handler around each place. What a handler gets in the JVM (JDK 17 and 25):
 * the first use an ExceptionInInitializerError or the Error itself, every later
 * use a NoClassDefFoundError. ObjectStreamClass.lookup starts the class in 25 only.
 */
public class ClassStarts {

    static class Failure extends RuntimeException {
    }

    static class Fatal extends Error {
    }

    static class Checked extends IOException {
    }

    /** The compiler wants a start that may end. */
    static boolean yes() {
        return System.nanoTime() != 0;
    }

    static void fail() {
        if (yes()) {
            throw new Failure();
        }
    }

    static class Called {
        static {
            fail();
        }

        static void touch() {
        }
    }

    static class WithError {
        static {
            if (yes()) {
                throw new Fatal();
            }
        }

        static void touch() {
        }
    }

    static class Above {
        static {
            fail();
        }

        static void inherited() {
        }
    }

    /** Has a start of its own, which a call through its name does not run. */
    static class Below extends Above {
        static {
            fail();
        }
    }

    static class Made {
        static {
            fail();
        }
    }

    static class Read {
        static Object field = new Object();

        static {
            fail();
        }
    }

    static class Written {
        static Object field;

        static {
            fail();
        }
    }

    static class Parent {
        static {
            fail();
        }
    }

    static class Child extends Parent {
        static void touch() {
        }
    }

    interface WithBody {
        Object MADE = make("body");

        default void nothing() {
        }
    }

    interface WithoutBody {
        Object MADE = make("none");
    }

    static class Implements implements WithBody, WithoutBody {
        static void touch() {
        }
    }

    interface Super {
        Object MADE = make("super");

        default void nothing() {
        }
    }

    interface Sub extends Super {
        Object OWN = make("sub");
    }

    static Object make(String name) {
        fail();
        return name;
    }

    static class Own {
        static Object field;

        static {
            fail();
        }

        static void inside() {
            try {
                field = "";
            } catch (Throwable e) {
                use(e);
            }
        }
    }

    static class Inner {
        static {
            fail();
        }

        static void touch() {
        }
    }

    static class Outer {
        static {
            Inner.touch();
        }

        static void touch() {
        }
    }

    static class NoStart {
        static void touch() {
        }
    }

    static class Around {
        static {
            fail();
        }

        static void touch() {
        }
    }

    static class Constant {
        static final int VALUE = 5;

        static {
            fail();
        }
    }

    static class Literal {
        static {
            fail();
        }
    }

    static class Element {
        static {
            fail();
        }
    }

    static class Sneaky {
        static {
            Object[] thrown = {new Checked()};
            ClassStarts.<RuntimeException>sneak((Throwable) thrown[0]);
        }

        static void touch() {
        }
    }

    @SuppressWarnings("unchecked")
    static <T extends Throwable> void sneak(Throwable e) throws T {
        throw (T) e;
    }

    /** Fails by an exception of the JVM, which no statement throws. */
    static class ByJvm {
        static Object nothing;
        static int length;

        static {
            length = nothing.hashCode();
        }

        static void touch() {
        }
    }

    interface Starter {
        void start();
    }

    static class Late implements Starter {
        @Override
        public void start() {
            fail();
        }
    }

    /** What its start lets out arrives over a virtual call, after the places are known. */
    static class Virtual {
        static {
            Starter[] all = {new Late()};
            all[0].start();
        }

        static void touch() {
        }
    }

    static class Referenced {
        static {
            fail();
        }

        static void touch() {
        }
    }

    static class Named {
        static {
            fail();
        }
    }

    static class NamedOnly {
        static {
            fail();
        }
    }

    static class Invoked {
        static {
            fail();
        }

        public static void touch() {
        }
    }

    static class Miscounted {
        static {
            fail();
        }

        public static void touch() {
        }
    }

    static class Constructed {
        static {
            fail();
        }

        public Constructed() {
        }
    }

    abstract static class Abstract {
        static {
            fail();
        }

        public Abstract() {
        }
    }

    static class Accessed {
        public static Object field = "";

        static {
            fail();
        }
    }

    enum One {
        A;

        static {
            fail();
        }
    }

    enum Two {
        A;

        static {
            fail();
        }
    }

    static class Stored implements Serializable {
        static {
            fail();
        }
    }

    interface Proxied {
        Object MADE = make("proxied");

        default void nothing() {
        }
    }

    public static void main(String[] args) {
        seen = new Object[99];
        staticCall();
        withError();
        throughTheClassBelow();
        creation();
        staticRead();
        staticWrite();
        startOfASuperclass();
        startOfAnInterface();
        interfaceBelowAnother();
        try {
            Own.inside();
        } catch (Throwable e) {
            // the first use is this call
        }
        startInAStart();
        noStart();
        aroundAnother();
        constant();
        literal();
        array();
        checkedException();
        byTheJvm();
        overAVirtualCall();
        reference();
        byName();
        byNameOnly();
        invoked();
        wrongNumberOfArguments();
        constructed();
        abstractConstructed();
        accessed();
        enumSet();
        enumValueOf();
        streamClass();
        proxy();
        if (args.length > 0) { // what the handlers got in the JVM
            for (int i = 0; i < count; ++i) {
                System.out.println(seen[i].getClass().getName()
                        + (seen[i] instanceof Throwable e ? " " + e.getCause() : ""));
            }
        }
    }

    static void staticCall() {
        try {
            Called.touch();
        } catch (Throwable e) {
            use(e);
            text(e.getMessage());
        }
    }

    static void withError() {
        try {
            WithError.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void throughTheClassBelow() {
        try {
            Below.inherited();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void creation() {
        try {
            use(new Made());
        } catch (Throwable e) {
            use(e);
        }
    }

    static void staticRead() {
        try {
            use(Read.field);
        } catch (Throwable e) {
            use(e);
        }
    }

    static void staticWrite() {
        try {
            Written.field = "";
        } catch (Throwable e) {
            use(e);
        }
    }

    static void startOfASuperclass() {
        try {
            Child.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void startOfAnInterface() {
        try {
            Implements.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void interfaceBelowAnother() {
        try {
            use(Sub.OWN);
        } catch (Throwable e) {
            use(e);
        }
    }

    static void startInAStart() {
        try {
            Outer.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void noStart() {
        try {
            NoStart.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void aroundAnother() {
        try {
            NoStart.touch();
        } catch (Throwable e) {
            use(e);
        }
        try {
            Around.touch();
        } catch (ExceptionInInitializerError e) {
            use(e);
        } catch (Error e) {
            // the other error
        }
    }

    static void constant() {
        try {
            use(new int[Constant.VALUE]);
        } catch (Throwable e) {
            use(e);
        }
    }

    static void literal() {
        try {
            use(Literal.class);
        } catch (Throwable e) {
            use(e);
        }
    }

    static void array() {
        try {
            use(new Element[1]);
        } catch (Throwable e) {
            use(e);
        }
    }

    static void checkedException() {
        try {
            Sneaky.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void byTheJvm() {
        try {
            ByJvm.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void overAVirtualCall() {
        try {
            Virtual.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void reference() {
        Runnable made = null;
        try {
            made = Referenced::touch;
        } catch (Throwable e) {
            use(e);
        }
        runs(made);
    }

    static void runs(Runnable made) {
        try {
            made.run();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void byName() {
        try {
            Class.forName("ClassStarts$Named");
        } catch (Throwable e) {
            use(e);
        }
    }

    static void byNameOnly() {
        try {
            Class.forName("ClassStarts$NamedOnly", false, ClassStarts.class.getClassLoader());
        } catch (Throwable e) {
            use(e);
        }
    }

    static void invoked() {
        try {
            Method method = Invoked.class.getDeclaredMethod("touch");
            method.invoke(null);
        } catch (Throwable e) {
            use(e);
        }
    }

    static void wrongNumberOfArguments() {
        try {
            Method method = Miscounted.class.getDeclaredMethod("touch");
            method.invoke(null, "one too many");
        } catch (Throwable e) {
            use(e);
        }
    }

    static void constructed() {
        try {
            Constructor<?> constructor = Constructed.class.getDeclaredConstructor();
            constructor.newInstance();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void abstractConstructed() {
        try {
            Constructor<?> constructor = Abstract.class.getDeclaredConstructor();
            constructor.newInstance();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void accessed() {
        try {
            Field field = Accessed.class.getDeclaredField("field");
            use(field.get(null));
        } catch (Throwable e) {
            use(e);
        }
    }

    static void enumSet() {
        try {
            use(EnumSet.noneOf(One.class));
        } catch (Throwable e) {
            use(e);
        }
    }

    static void enumValueOf() {
        try {
            use(Enum.valueOf(Two.class, "A"));
        } catch (Throwable e) {
            use(e);
        }
    }

    static void streamClass() {
        try {
            use(ObjectStreamClass.lookup(Stored.class));
        } catch (Throwable e) {
            use(e);
        }
    }

    static void proxy() {
        try {
            InvocationHandler handler = (self, method, args) -> null;
            use(Proxy.newProxyInstance(ClassStarts.class.getClassLoader(), new Class<?>[]{Proxied.class}, handler));
        } catch (Throwable e) {
            use(e);
        }
    }

    /** No call into the JDK: some of these stand inside a handler. */
    static void use(Object o) {
        seen[count++] = o;
    }

    static Object[] seen; // filled in main: this class has no start of its own

    static int count;

    static void text(String text) {
    }
}
