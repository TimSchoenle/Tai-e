import java.io.IOException;
import java.io.ObjectStreamClass;
import java.io.Serializable;
import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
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

    /** Not even an Exception. */
    static class Bare extends Throwable {
    }

    static int zero;

    /** The compiler wants a start that may end. */
    static boolean yes() {
        return zero == 0;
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

    @SuppressWarnings("unchecked")
    static <T extends Throwable> void sneakBare(Bare e) throws T {
        throw (T) (Throwable) e;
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

    interface Castable {
    }

    /** Named by no text the analysis knows. The JVM never comes to the throw. */
    static class ByCast implements Castable {
        static {
            fail();
        }

        public ByCast() throws Checked {
            if (!yes()) {
                throw new Checked();
            }
        }
    }

    interface CastableToo {
    }

    static class ByCastOfClass implements CastableToo {
        static {
            fail();
        }

        public ByCastOfClass() {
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

    static class Left {
        static {
            fail();
        }

        static void touch() {
        }
    }

    static class Right {
        static {
            fail();
        }

        static void touch() {
        }
    }

    static class Again {
        static {
            fail();
        }

        static void touch() {
        }
    }

    static class Shared {
        static {
            fail();
        }
    }

    static class SiblingOne extends Shared {
        static void touch() {
        }
    }

    /** Its own start never runs in the JVM: the one above fails before. */
    static class SiblingTwo extends Shared {
        static {
            fail();
        }

        static void touch() {
        }
    }

    static class ByBare {
        static {
            ClassStarts.<RuntimeException>sneakBare(new Bare());
        }

        static void touch() {
        }
    }

    interface OwnInterface {
        Object MADE = make("own");

        static void insideInterface() {
            try {
                use(MADE);
            } catch (Throwable e) {
                use(e);
            }
        }
    }

    static class Hidden {
        static {
            fail();
        }

        static void touch() {
        }
    }

    /** A class does not start it, as it has no body of an instance method. */
    interface Called2 {
        Object MADE = make("called");

        void touch();
    }

    public static class Below2 implements Called2 {
        @Override
        public void touch() {
        }
    }

    static class Handled {
        static {
            fail();
        }

        static void touch() {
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
        byCast(new String("ClassStarts$ByCast".toCharArray()));
        byCastOfClass(new String("ClassStarts$ByCastOfClass".toCharArray()));
        accessed();
        enumSet();
        enumValueOf();
        streamClass();
        proxy();
        twoStarts();
        twoTogether();
        twice();
        siblings();
        bareThrowable();
        try {
            OwnInterface.insideInterface();
        } catch (Throwable e) {
            // the first use is this call
        }
        besideErrorsOfItsOwn(new NoClassDefFoundError(), new ExceptionInInitializerError());
        invokedOnTheInterface();
        handleMade();
        handleCalled();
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

    static void byCast(String name) {
        try {
            Castable made = (Castable) Class.forName(name, false, ClassStarts.class.getClassLoader())
                    .getDeclaredConstructor().newInstance();
        } catch (Throwable e) {
            use(e);
        }
    }

    @SuppressWarnings("deprecation")
    static void byCastOfClass(String name) {
        try {
            CastableToo made = (CastableToo) Class.forName(name, false,
                    ClassStarts.class.getClassLoader()).newInstance();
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

    /** Each handler gets the errors of its own place. */
    static void twoStarts() {
        try {
            Left.touch();
        } catch (Throwable e) {
            use(e);
        }
        try {
            Right.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void twoTogether() {
        try {
            Left.touch();
            Right.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    /** One statement, the first use and a later one. */
    static void twice() {
        for (int i = 0; i < 2; ++i) {
            try {
                Again.touch();
            } catch (Throwable e) {
                use(e);
            }
        }
    }

    static void siblings() {
        try {
            SiblingOne.touch();
        } catch (Throwable e) {
            use(e);
        }
        try {
            SiblingTwo.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void bareThrowable() {
        try {
            ByBare.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    /** The handler holds errors of the same classes that are not of the start. */
    static void besideErrorsOfItsOwn(Error later, Error first) {
        try {
            if (!yes()) {
                throw later;
            }
            if (!yes()) {
                throw first;
            }
            Hidden.touch();
        } catch (Throwable e) {
            use(e);
        }
    }

    static void invokedOnTheInterface() {
        try {
            Method method = Called2.class.getMethod("touch");
            method.invoke(new Below2());
        } catch (Throwable e) {
            use(e);
        }
    }

    static MethodHandle handle;

    static void handleMade() {
        try {
            handle = MethodHandles.lookup().findStatic(Handled.class, "touch",
                    MethodType.methodType(void.class));
        } catch (Throwable e) {
            use(e);
        }
    }

    static void handleCalled() {
        try {
            handle.invokeExact();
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
