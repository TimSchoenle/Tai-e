import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.reflect.InvocationHandler;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.Proxy;
import java.lang.reflect.UndeclaredThrowableException;
import java.util.Arrays;
import java.util.Set;
import java.util.TreeSet;

/**
 * Objects of the classes that {@code Proxy.newProxyInstance} makes at run
 * time. Each nested class is a program; every static method of it with one
 * parameter of type {@code Object} notes in {@link #SEEN} what arrives there.
 */
class Proxies {

    static final Set<String> SEEN = new TreeSet<>();

    static void note(String place, Object value) {
        if (value != null) {
            SEEN.add(place + " " + (Proxy.isProxyClass(value.getClass())
                    ? "proxy of " + Arrays.stream(value.getClass().getInterfaces()).map(Class::getName).toList()
                    : value.getClass().getName()));
        }
    }

    static Object proxy(Class<?> type, InvocationHandler handler) {
        return Proxy.newProxyInstance(Proxies.class.getClassLoader(), new Class<?>[]{type}, handler);
    }

    static class A {
    }

    static class B {
    }

    static class C {
    }

    interface Shape {
        Object make(A a);
    }

    interface Other {
        Object make(A a);

        B only(B b);
    }

    interface Numbers {
        int count(long l, A a);

        void nothing();
    }

    interface Defaults {
        default Object given(A a) {
            return a;
        }
    }

    static class CheckedA extends Exception {
    }

    static class CheckedB extends Exception {
    }

    static class Unchecked extends RuntimeException {
    }

    interface Throwing {
        void run() throws CheckedA;
    }

    /** A handler that is an object of a class: all it is given and gives back. */
    static class HandlerObject {

        static class Handler implements InvocationHandler {
            @Override
            public Object invoke(Object proxy, Method method, Object[] args) {
                self(proxy);
                method(method);
                argument(args[0]);
                return new B();
            }
        }

        static void self(Object o) {
            note("self", o);
        }

        static void method(Object o) {
            note("method", o);
        }

        static void argument(Object o) {
            note("argument", o);
        }

        static void result(Object o) {
            note("result", o);
        }

        public static void main(String[] args) {
            Shape shape = (Shape) proxy(Shape.class, new Handler());
            result(shape.make(new A()));
        }
    }

    /** The handler is a lambda with a captured value, then a method reference. */
    static class FunctionHandlers {

        static Object answer(Object proxy, Method method, Object[] args) {
            argument(args[0]);
            return args[0];
        }

        static void argument(Object o) {
            note("argument", o);
        }

        static void lambdaResult(Object o) {
            note("lambdaResult", o);
        }

        static void referenceResult(Object o) {
            note("referenceResult", o);
        }

        public static void main(String[] args) {
            C captured = new C();
            lambdaResult(((Shape) proxy(Shape.class, (p, m, a) -> captured)).make(new A()));
            referenceResult(((Other) proxy(Other.class, FunctionHandlers::answer)).only(new B()));
        }
    }

    /** Two interfaces with one method in common; a cast from one to the other. */
    static class TwoInterfaces {

        static void declaredBy(Object o) {
            note("declaredBy", o);
        }

        static void first(Object o) {
            note("first", o);
        }

        static void second(Object o) {
            note("second", o);
        }

        static void self(Object o) {
            note("self", o);
        }

        public static void main(String[] args) {
            Object proxy = Proxy.newProxyInstance(Proxies.class.getClassLoader(),
                    new Class<?>[]{Shape.class, Other.class}, (p, m, a) -> {
                        declaredBy(m.getDeclaringClass() == Shape.class ? new A() : new B());
                        return m.getName().equals("only") ? new B() : new C();
                    });
            self(proxy);
            Shape shape = (Shape) proxy;
            first(shape.make(new A()));
            Other other = (Other) shape;
            second(other.only(new B()));
        }
    }

    /** The methods of Object and a default method go to the handler, not to a body. */
    static class ObjectMethods {

        static void name(Object o) {
            note("name", o);
        }

        static void compared(Object o) {
            note("compared", o);
        }

        static void given(Object o) {
            note("given", o);
        }

        public static void main(String[] args) {
            Object proxy = proxy(Defaults.class, (p, m, a) -> switch (m.getName()) {
                case "toString" -> new String("name");
                case "hashCode" -> hash();
                case "equals" -> {
                    compared(a[0]);
                    yield Boolean.TRUE;
                }
                default -> new C();
            });
            name(proxy.toString());
            if (proxy.equals(new B()) && proxy.hashCode() == 7) {
                given(((Defaults) proxy).given(new A()));
            }
        }

        static Integer hash() {
            name(new C());
            return 7;
        }
    }

    /** Primitive arguments arrive in boxes; without arguments the array is null. */
    static class Primitives {

        static void box(Object o) {
            note("box", o);
        }

        static void argument(Object o) {
            note("argument", o);
        }

        static void array(Object o) {
            note("array", o);
        }

        static void after(Object o) {
            note("after", o);
        }

        public static void main(String[] args) {
            Numbers numbers = (Numbers) proxy(Numbers.class, (p, m, a) -> {
                array(a);
                if (a == null) {
                    return null;
                }
                box(a[0]);
                argument(a[1]);
                return 3;
            });
            if (numbers.count(5L, new A()) == 3) {
                numbers.nothing();
                after(new B());
            }
        }
    }

    /** A declared exception and an unchecked one pass, another one is wrapped. */
    static class Exceptions {

        static void declared(Object o) {
            note("declared", o);
        }

        static void unchecked(Object o) {
            note("unchecked", o);
        }

        static void wrapped(Object o) {
            note("wrapped", o);
        }

        static void cause(Object o) {
            note("cause", o);
        }

        static void call(InvocationHandler handler) {
            try {
                ((Throwing) proxy(Throwing.class, handler)).run();
            } catch (CheckedA e) {
                declared(e);
            } catch (UndeclaredThrowableException e) {
                wrapped(e);
                cause(e.getUndeclaredThrowable());
            } catch (RuntimeException e) {
                unchecked(e);
            }
        }

        public static void main(String[] args) {
            call((p, m, a) -> {
                throw new CheckedA();
            });
            call((p, m, a) -> {
                throw new CheckedB();
            });
            call((p, m, a) -> {
                throw new Unchecked();
            });
        }
    }

    /** Method.invoke on a proxy, and the way back from a proxy to its handler. */
    /**
     * The handler calls the method it is given on another object: what most
     * handlers do.
     */
    static class Delegating {

        static class Target implements Shape {
            @Override
            public Object make(A a) {
                argument(a);
                return new B();
            }
        }

        static void argument(Object o) {
            note("argument", o);
        }

        static void result(Object o) {
            note("result", o);
        }

        public static void main(String[] args) {
            Target target = new Target();
            Shape shape = (Shape) proxy(Shape.class, (p, m, a) -> m.invoke(target, a));
            result(shape.make(new A()));
        }
    }

    static class Reflective {

        static class Handler implements InvocationHandler {
            @Override
            public Object invoke(Object proxy, Method method, Object[] args) {
                argument(args[0]);
                return new C();
            }
        }

        static void argument(Object o) {
            note("argument", o);
        }

        static void result(Object o) {
            note("result", o);
        }

        static void handler(Object o) {
            note("handler", o);
        }

        public static void main(String[] args)
                throws NoSuchMethodException, IllegalAccessException, InvocationTargetException {
            Object proxy = proxy(Shape.class, new Handler());
            handler(Proxy.getInvocationHandler(proxy));
            result(Shape.class.getMethod("make", A.class).invoke(proxy, new A()));
        }
    }

    /** A second object of the class of the first, by its constructor. */
    static class ByConstructor {

        static class First implements InvocationHandler {
            @Override
            public Object invoke(Object proxy, Method method, Object[] args) {
                first(args[0]);
                return null;
            }
        }

        static class Second implements InvocationHandler {
            @Override
            public Object invoke(Object proxy, Method method, Object[] args) {
                second(args[0]);
                return null;
            }
        }

        static void first(Object o) {
            note("first", o);
        }

        static void second(Object o) {
            note("second", o);
        }

        public static void main(String[] args) throws ReflectiveOperationException {
            Object proxy = proxy(Shape.class, new First());
            ((Shape) proxy).make(new A());
            ((Shape) proxy.getClass().getConstructor(InvocationHandler.class)
                    .newInstance(new Second())).make(new A());
        }
    }

    /**
     * The object of an unknown class is cast to an interface that a proxy
     * implements, too.
     */
    static class BesideAnUnknownClass {

        static void made(Object o) {
            note("made", o);
        }

        static void unknown(Object o) {
            note("unknown", o);
        }

        static void handled(Object o) {
            note("handled", o);
        }

        /** Takes what the constructor of a class made by Proxy takes. */
        static class Handled implements Shape {
            Handled(InvocationHandler handler) {
            }

            @Override
            public Object make(A a) {
                return null;
            }
        }

        public static void main(String[] args) throws ReflectiveOperationException {
            made(proxy(Shape.class, (p, m, a) -> null));
            if (args.length > 0) {
                Shape shape = (Shape) Class.forName(new String(args[0]))
                        .getDeclaredConstructor().newInstance();
                unknown(shape);
                InvocationHandler handler = (p, m, a) -> null;
                handled((Shape) Class.forName(new String(args[0]))
                        .getDeclaredConstructor(InvocationHandler.class).newInstance(handler));
            }
        }
    }

    /**
     * The handler asks for the classes below an interface that its proxy
     * implements: they are looked up when the made class is there.
     */
    static class ClassesBelow {

        static void permitted(Object o) {
            note("permitted", o);
        }

        static void cast(Object o) {
            note("cast", o);
        }

        static Object below(Object proxy, Method method, Object[] args) throws ReflectiveOperationException {
            InvocationHandler handler = (p, m, a) -> null;
            Class<?>[] permitted = Shape.class.getPermittedSubclasses();
            if (permitted != null) {
                permitted(permitted[0].getDeclaredConstructor(InvocationHandler.class).newInstance(handler));
            }
            if (args == null) {
                Class<?> unknown = Class.forName(new String(method.getName()));
                Shape shape = (Shape) unknown.newInstance();
                cast(unknown.getDeclaredConstructor(InvocationHandler.class).newInstance(handler));
            }
            return null;
        }

        public static void main(String[] args) {
            ((Shape) proxy(Shape.class, ClassesBelow::below)).make(new A());
        }
    }

    /** Making the object starts an interface that has a default method. */
    static class StartsTheInterface {

        interface Started {

            Object VALUE = start();

            default void nothing() {
            }
        }

        static Object start() {
            started(new A());
            return null;
        }

        static void started(Object o) {
            note("started", o);
        }

        public static void main(String[] args) {
            proxy(Started.class, (p, m, a) -> null);
        }
    }

    /**
     * The interface comes from a set of classes; one of them is no interface,
     * and the JVM makes no class for it.
     */
    static class SeveralClasses {

        static final Class<?>[] TYPES = {Shape.class, Defaults.class, A.class};

        static void made(Object o) {
            note("made", o);
        }

        static void refused(Object o) {
            note("refused", o);
        }

        public static void main(String[] args) {
            for (Class<?> type : TYPES) {
                try {
                    made(proxy(type, (p, m, a) -> null));
                } catch (IllegalArgumentException e) {
                    refused(e);
                }
            }
        }
    }

    /** One interface is known, the name of the other is made at run time. */
    static class TestedInterface {

        @interface First {
            Class<?> first() default A.class;

            Class<?> value() default A.class;
        }

        @interface Second {
            Class<?> second() default B.class;

            Class<?> value() default B.class;
        }

        /** Has the methods of an annotation type, but is none. */
        interface Like {
            Class<?> value();
        }

        static class Real implements Like {
            @Override
            public Class<?> value() {
                called(this);
                return C.class;
            }
        }

        /** The shape of the handler of annotations in the JDK. */
        static class Handler implements InvocationHandler {

            private final Class<?> type;

            private Method[] members;

            Handler(Class<?> type) {
                if (!type.isAnnotation()) {
                    throw new IllegalArgumentException(type.getName());
                }
                this.type = type;
            }

            private Method[] members() {
                if (members == null) {
                    members = type.getDeclaredMethods();
                }
                return members;
            }

            @Override
            public Object invoke(Object proxy, Method method, Object[] args) throws Throwable {
                switch (method.getName()) {
                    case "equals":
                        return same(args[0]);
                    case "hashCode":
                        return 7;
                    case "toString":
                        return type.getName();
                    default:
                        invoked(method.getDeclaringClass() == First.class ? new A() : new B());
                        return A.class;
                }
            }

            private boolean same(Object other) throws Throwable {
                for (Method member : members()) {
                    result(member.invoke(other));
                }
                return true;
            }

            void name() {
                for (Method member : members()) {
                    named(member);
                }
            }
        }

        static void made(Object o) {
            note("made", o);
        }

        static void called(Object o) {
            note("called", o);
        }

        static void invoked(Object o) {
            note("invoked", o);
        }

        static void result(Object o) {
            note("result", o);
        }

        static void named(Object o) {
            note("named", o);
        }

        static Object proxyOf(Class<?> type) {
            Handler handler = new Handler(type);
            handler.name();
            return Proxy.newProxyInstance(Proxies.class.getClassLoader(), new Class<?>[]{type}, handler);
        }

        public static void main(String[] args) {
            Class<?>[] types = {First.class, Second.class, Like.class, A.class};
            for (Class<?> type : types) {
                try {
                    Object proxy = proxyOf(type);
                    made(proxy);
                    proxy.equals(proxyOf(type));
                } catch (IllegalArgumentException e) {
                    new Real().value();
                }
            }
        }
    }

    /** The array keeps the class that the parameter had before. */
    static class AssignedAfterTheArray {

        @interface Mark {
        }

        static void made(Object o) {
            note("made", o);
        }

        static Object proxyOf(Class<?> type, boolean other) {
            Class<?>[] types = {type};
            if (other) {
                type = Mark.class;
            }
            if (!type.isAnnotation()) {
                return null;
            }
            return Proxy.newProxyInstance(Proxies.class.getClassLoader(), types, (p, m, a) -> null);
        }

        public static void main(String[] args) {
            made(proxyOf(Shape.class, false));
            made(proxyOf(Shape.class, true));
            made(proxyOf(Mark.class, false));
        }
    }

    static class KnownAndUnknown {

        static void made(Object o) {
            note("made", o);
        }

        public static void main(String[] args) throws ClassNotFoundException {
            Class<?> type = args.length == 0 ? Shape.class
                    : Class.forName(new String(args[0]));
            made(proxy(type, (p, m, a) -> null));
        }
    }

    /** Ways to a proxy, or to a default method on one, that have no rule. */
    static class OtherWays {

        interface Factory {
            Object make(ClassLoader loader, Class<?>[] types, InvocationHandler handler);
        }

        @SuppressWarnings("deprecation")
        public static void main(String[] args) throws Throwable {
            ClassLoader loader = Proxies.class.getClassLoader();
            Class<?>[] types = {Defaults.class};
            InvocationHandler handler = (p, m, a) -> InvocationHandler.invokeDefault(p, m, a);
            Factory factory = Proxy::newProxyInstance;
            ((Defaults) factory.make(loader, types, handler)).given(new A());
            ((Defaults) proxy(Defaults.class, handler)).given(new A());
            Proxy.getProxyClass(loader, types);
            Proxy.class.getMethod("newProxyInstance", ClassLoader.class, Class[].class,
                    InvocationHandler.class).invoke(null, loader, types, handler);
            MethodHandles.lookup().findStatic(Proxy.class, "newProxyInstance",
                    MethodType.methodType(Object.class, ClassLoader.class, Class[].class,
                            InvocationHandler.class)).invoke(loader, types, handler);
            MethodHandles.lookup().unreflect(Proxy.class.getMethod("newProxyInstance",
                    ClassLoader.class, Class[].class, InvocationHandler.class))
                    .invoke(loader, types, handler);
        }
    }

    /** The array of interfaces has no fixed shape: the place stays open. */
    static class OpenShape {

        static void made(Object o) {
            note("made", o);
        }

        interface Both extends Shape, Defaults {
        }

        static class Real implements Shape, Defaults {
            @Override
            public Object make(A a) {
                return a;
            }
        }

        public static void main(String[] args) {
            made(Proxy.newProxyInstance(Proxies.class.getClassLoader(),
                    Real.class.getInterfaces(), (p, m, a) -> null));
        }
    }
}
