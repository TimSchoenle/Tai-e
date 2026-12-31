import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.reflect.AnnotatedElement;
import java.lang.reflect.Array;
import java.lang.reflect.Constructor;
import java.lang.reflect.Executable;
import java.lang.reflect.Field;
import java.lang.reflect.Member;
import java.lang.reflect.Method;
import java.lang.reflect.Parameter;
import java.lang.reflect.Proxy;
import java.lang.reflect.RecordComponent;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;
import java.util.function.Supplier;

/**
 * What the getters of member objects give. The JVM fills the fields of these
 * objects itself, no bytecode does. Every static method with one parameter
 * of type {@code Object} notes in {@link #SEEN} what arrives there.
 */
class MemberFields {

    static final Set<String> SEEN = new TreeSet<>();

    static void note(String place, Object value) {
        if (value != null) {
            SEEN.add(place + " " + (value instanceof Class<?> c ? "class " + c.getTypeName()
                    : value instanceof String s ? "text " + s
                    : value instanceof Member m ? "member " + m.getName()
                    : value.getClass().getTypeName()));
        }
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Mark {
    }

    static class Given {
    }

    static class Second {
    }

    static class Made {
    }

    static class Failure extends Exception {
    }

    /** One member of each kind. */
    static class Sample {
        @Mark
        public Made held;

        @Mark
        public Sample(@Mark Given given, int number) throws Failure {
        }

        @Mark
        public Made make(@Mark Given given, Second[] second) throws Failure {
            return null;
        }
    }

    record Pair(Given left) {
    }

    static class OfMethod {
        public static void main(String[] args) {
            Method method = Sample.class.getDeclaredMethods()[0];
            declaringClass(method.getDeclaringClass());
            name(method.getName());
            returnType(method.getReturnType());
            genericReturnType(method.getGenericReturnType());
            for (Class<?> each : method.getParameterTypes()) {
                parameterType(each);
            }
            for (Class<?> each : method.getExceptionTypes()) {
                exceptionType(each);
            }
        }

        static void declaringClass(Object o) { note("declaringClass", o); }

        static void name(Object o) { note("name", o); }

        static void returnType(Object o) { note("returnType", o); }

        static void genericReturnType(Object o) { note("genericReturnType", o); }

        static void parameterType(Object o) { note("parameterType", o); }

        static void exceptionType(Object o) { note("exceptionType", o); }
    }

    static class OfConstructor {
        public static void main(String[] args) {
            Constructor<?> constructor = Sample.class.getDeclaredConstructors()[0];
            declaringClass(constructor.getDeclaringClass());
            for (Class<?> each : constructor.getParameterTypes()) {
                parameterType(each);
            }
            for (Class<?> each : constructor.getExceptionTypes()) {
                exceptionType(each);
            }
        }

        static void declaringClass(Object o) { note("declaringClass", o); }

        static void parameterType(Object o) { note("parameterType", o); }

        static void exceptionType(Object o) { note("exceptionType", o); }
    }

    static class OfField {
        public static void main(String[] args) {
            Field field = Sample.class.getDeclaredFields()[0];
            declaringClass(field.getDeclaringClass());
            name(field.getName());
            type(field.getType());
            genericType(field.getGenericType());
        }

        static void declaringClass(Object o) { note("declaringClass", o); }

        static void name(Object o) { note("name", o); }

        static void type(Object o) { note("type", o); }

        static void genericType(Object o) { note("genericType", o); }
    }

    static class OfParameter {
        public static void main(String[] args) {
            for (Parameter parameter : Sample.class.getDeclaredMethods()[0].getParameters()) {
                executable(parameter.getDeclaringExecutable());
                type(parameter.getType());
            }
        }

        static void executable(Object o) { note("executable", o); }

        static void type(Object o) { note("type", o); }
    }

    static class OfComponent {
        public static void main(String[] args) {
            for (RecordComponent component : Pair.class.getRecordComponents()) {
                record(component.getDeclaringRecord());
                name(component.getName());
                type(component.getType());
                accessor(component.getAccessor());
            }
        }

        static void record(Object o) { note("record", o); }

        static void name(Object o) { note("name", o); }

        static void type(Object o) { note("type", o); }

        static void accessor(Object o) { note("accessor", o); }
    }

    /** By an interface of the member classes, and by reflection. */
    static class Indirect {
        public static void main(String[] args) throws Exception {
            Member member = Sample.class.getDeclaredFields()[0];
            declaringClass(member.getDeclaringClass());
            name(member.getName());
            AnnotatedElement element = Sample.class.getDeclaredMethods()[0];
            if (element instanceof Method method) {
                returnType(method.getReturnType());
            }
            Method getter = Field.class.getMethod("getType");
            byReflection(getter.invoke(Sample.class.getDeclaredFields()[0]));
        }

        static void declaringClass(Object o) { note("declaringClass", o); }

        static void name(Object o) { note("name", o); }

        static void returnType(Object o) { note("returnType", o); }

        static void byReflection(Object o) { note("byReflection", o); }
    }

    /** The classes that a getter gives are used like named ones. */
    static class Used {
        public static void main(String[] args) throws Exception {
            for (Method method : Sample.class.getDeclaredMethods()) {
                made(method.getReturnType().getDeclaredConstructor().newInstance());
            }
        }

        static void made(Object o) { note("made", o); }
    }

    /** The handler of a proxy makes its answer from the return type of the method it is asked for. */
    static class ByProxy {
        interface Library {
            Made allocate(Given given);
        }

        public static void main(String[] args) {
            Library library = (Library) Proxy.newProxyInstance(ByProxy.class.getClassLoader(),
                    new Class<?>[] {Library.class}, (proxy, method, given) ->
                            method.getReturnType().getDeclaredConstructor().newInstance());
            allocated(library.allocate(new Given()));
        }

        static void allocated(Object o) { note("allocated", o); }
    }

    /** Each call gets what its own member has. */
    static class Apart {
        static class Two {
            public Made first(Given given) {
                return null;
            }

            public Second second(Made made, Second second) throws Failure {
                return null;
            }
        }

        public static void main(String[] args) throws Exception {
            Method first = Two.class.getMethod("first", Given.class);
            Method second = Two.class.getMethod("second", Made.class, Second.class);
            firstReturn(first.getReturnType());
            secondReturn(second.getReturnType());
            for (Class<?> each : first.getParameterTypes()) {
                firstParameter(each);
            }
            Executable executable = second;
            for (Class<?> each : executable.getParameterTypes()) {
                secondParameter(each);
            }
            for (Class<?> each : first.getExceptionTypes()) {
                firstException(each);
            }
            for (Class<?> each : second.getExceptionTypes()) {
                secondException(each);
            }
        }

        static void firstReturn(Object o) { note("firstReturn", o); }

        static void secondReturn(Object o) { note("secondReturn", o); }

        static void firstParameter(Object o) { note("firstParameter", o); }

        static void secondParameter(Object o) { note("secondParameter", o); }

        static void firstException(Object o) { note("firstException", o); }

        static void secondException(Object o) { note("secondException", o); }
    }

    /** What code stores into the array it got stays there. */
    static class Stored {
        public static void main(String[] args) throws Exception {
            Method method = Apart.Two.class.getMethod("first", Given.class);
            Class<?>[] changed = method.getParameterTypes();
            changed[0] = Second.class;
            for (Class<?> each : method.getParameterTypes()) {
                parameter(each);
            }
            Method other = Apart.Two.class.getMethod("second", Made.class, Second.class);
            Class<?>[] changedTypes = other.getExceptionTypes();
            changedTypes[0] = Given.class;
            for (Class<?> each : other.getExceptionTypes()) {
                exception(each);
            }
        }

        static void parameter(Object o) { note("parameter", o); }

        static void exception(Object o) { note("exception", o); }
    }

    /** The class of a member that is only tested in one method and made in another. */
    static class ByUse {
        public static void main(String[] args) throws Exception {
            Method make = Sample.class.getDeclaredMethod("make", Given.class, Second[].class);
            if (!isMade(make) || !nameOf(make).contains("Made") || !isOwn(make)) {
                throw new AssertionError();
            }
            if (kept(make) != Made.class) {
                throw new AssertionError();
            }
            new Front().next().next().next().hand(make);
        }

        static boolean isMade(Method method) {
            return method.getReturnType() == Made.class;
        }

        static String nameOf(Method method) {
            return method.getReturnType().getName();
        }

        static boolean isOwn(Method method) {
            return method.getDeclaringClass().isAssignableFrom(Sample.class);
        }

        /** One caller compares the class, one that is reached later hands it on. */
        static Class<?> kept(Method method) {
            return method.getReturnType();
        }

        static void late(Object value) {
            if (((Class<?>) value).getDeclaredConstructors().length > 0) {
                note("late", value);
            }
        }

        interface Step {
            Step next();

            default void hand(Method method) {
                late(kept(method));
            }

            default void hand(ByField.Holder holder) {
                ByField.late(ByField.read(holder));
            }

            default void hand(Object object, Method method) {
                Together.late(Together.either(object, method, true));
                Together.late(Together.either(object, method, false));
            }
        }

        static class Front implements Step {
            public Step next() {
                return new Middle();
            }
        }

        static class Middle implements Step {
            public Step next() {
                return new Back();
            }
        }

        static class Back implements Step {
            public Step next() {
                return new Back();
            }
        }
    }

    /** The class of a member goes through a private field. */
    static class ByField {
        static class Holder {
            private Class<?> typeInField;
        }

        public static void main(String[] args) throws Exception {
            Method make = Sample.class.getDeclaredMethod("make", Given.class, Second[].class);
            Holder holder = new Holder();
            holder.typeInField = make.getReturnType();
            if (!ByUse.isMade(make) || read(holder) != Made.class) {
                throw new AssertionError();
            }
            new ByUse.Front().next().next().next().hand(holder);
        }

        static Class<?> read(Holder holder) {
            return holder.typeInField;
        }

        static void late(Object value) {
            if (((Class<?>) value).getDeclaredConstructors().length > 0) {
                note("late", value);
            }
        }
    }

    /** One method gives the class of an array or that of a member. */
    static class Together {
        public static void main(String[] args) throws Exception {
            Method make = Sample.class.getDeclaredMethod("make", Given.class, Second[].class);
            Given[] given = new Given[0];
            if (!ByUse.isMade(make) || either(given, make, true) != Given[].class
                    || either(given, make, false) != Made.class) {
                throw new AssertionError();
            }
            new ByUse.Front().next().next().next().hand(given, make);
        }

        static Class<?> either(Object object, Method method, boolean ofObject) {
            if (ofObject) {
                return object.getClass();
            }
            return method.getReturnType();
        }

        static void late(Object value) {
            if (((Class<?>) value).getDeclaredConstructors() != null) {
                note("late", value);
            }
        }
    }

    /** Its class file is taken away before the analysis; other class files still name it as a class. */
    static class Gone {
    }

    static class WithGone {
        Gone[][] held;

        MemberFieldsGone make(MemberFieldsGone[] first, Gone[] given, Second[] second) {
            return null;
        }
    }

    record GonePair(MemberFieldsGone left, MemberFieldsGone[] right, Gone[] last) {
    }

    /** Members whose types are a class that is not there, and arrays of it. */
    static class OfGone {
        public static void main(String[] args) throws Exception {
            Method method = WithGone.class.getDeclaredMethods()[0];
            use(method.getReturnType());
            returnType(method.getReturnType());
            for (Class<?> each : method.getParameterTypes()) {
                use(each);
                parameterType(each);
            }
            use(WithGone.class.getDeclaredFields()[0].getType());
            fieldType(WithGone.class.getDeclaredFields()[0].getType());
        }

        static void returnType(Object o) { note("returnType", o); }

        static void parameterType(Object o) { note("parameterType", o); }

        static void fieldType(Object o) { note("fieldType", o); }
    }

    static class OfGoneComponent {
        public static void main(String[] args) throws Exception {
            for (RecordComponent component : GonePair.class.getRecordComponents()) {
                use(component.getType());
                type(component.getType());
            }
        }

        static void type(Object o) { note("type", o); }
    }

    /** Makes arrays and objects of a class, and of the elements of an array class, and stores into them. */
    static void use(Class<?> type) throws Exception {
        Object[] array = (Object[]) Array.newInstance(type, 1);
        array[0] = new Made();
        type.cast(array[0]);
        Class<?> element = type.getComponentType();
        if (element != null) {
            Object[] elements = (Object[]) Array.newInstance(element, 1);
            elements[0] = new Made();
            element.cast(elements[0]);
            element.getDeclaredConstructor().newInstance();
        }
    }

    /** Getters called by method references and by {@code Method.invoke}. */
    static class Handed {
        public static void main(String[] args) throws Exception {
            Method method = Sample.class.getDeclaredMethods()[0];
            Function<Method, Class<?>> owner = Method::getDeclaringClass;
            declaringClass(owner.apply(method));
            Function<Method, Class<?>> type = Method::getReturnType;
            returnType(type.apply(method));
            Function<Method, Class<?>[]> types = Method::getParameterTypes;
            for (Class<?> each : types.apply(method)) {
                parameterType(each);
            }
            Supplier<Class<?>[]> bound = method::getExceptionTypes;
            for (Class<?> each : bound.get()) {
                exceptionType(each);
            }
            Method getter = Method.class.getMethod("getParameterTypes");
            for (Class<?> each : (Class<?>[]) getter.invoke(method)) {
                byReflection(each);
            }
        }

        static void declaringClass(Object o) { note("declaringClass", o); }

        static void returnType(Object o) { note("returnType", o); }

        static void parameterType(Object o) { note("parameterType", o); }

        static void exceptionType(Object o) { note("exceptionType", o); }

        static void byReflection(Object o) { note("byReflection", o); }
    }

    /**
     * An object that the library copies from a member: the JVM refuses this
     * call, but the library makes it itself for each member it gives out.
     */
    static class OfCopy {
        public static void main(String[] args) throws Exception {
            Method method = (Method) Method.class.getDeclaredMethod("copy")
                    .invoke(Sample.class.getDeclaredMethods()[0]);
            returnType(method.getReturnType());
            for (Class<?> each : method.getParameterTypes()) {
                parameterType(each);
            }
        }

        static void returnType(Object o) { note("returnType", o); }

        static void parameterType(Object o) { note("parameterType", o); }
    }
}

/** As {@code Gone}, but only the types of members name it. */
class MemberFieldsGone {
}
