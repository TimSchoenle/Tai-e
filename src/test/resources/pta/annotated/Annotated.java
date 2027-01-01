import annotated.ByDefault;
import annotated.Mark;
import annotated.MissingDefault;
import annotated.OnComponent;
import annotated.OnlyByComponent;
import annotated.Reads;

import java.lang.annotation.Annotation;
import java.lang.annotation.ElementType;
import java.lang.annotation.Inherited;
import java.lang.annotation.Repeatable;
import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.annotation.Target;
import java.lang.reflect.AnnotatedElement;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.InvocationHandler;
import java.lang.reflect.Method;
import java.lang.reflect.Proxy;
import java.util.Arrays;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;
import java.util.function.Supplier;

/**
 * Annotations read by reflection. Each nested class with a main method is a
 * program; every static method of it with one parameter of type
 * {@code Object} notes in {@link #SEEN} what arrives there, a text as it is.
 */
class Annotated {

    static final Set<String> SEEN = new TreeSet<>();

    static void note(String place, Object value) {
        if (value != null) {
            SEEN.add(place + " " + (value instanceof String ? "text " + value
                    : Proxy.isProxyClass(value.getClass())
                    ? "proxy of " + Arrays.stream(value.getClass().getInterfaces()).map(Class::getName).toList()
                    : value instanceof Class<?> type ? "class " + type.getName()
                    : value.getClass().getName()));
        }
    }

    enum Kind {
        ONE, TWO {
            @Override
            Object made() {
                return new Second();
            }
        };

        Object made() {
            return new First();
        }
    }

    static class First {
    }

    static class Second {
    }

    static class Third {
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Named {
        String value();
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface All {
        String text() default "the default";

        Class<?> type() default First.class;

        Kind kind() default Kind.ONE;

        Named named() default @Named("inside");

        int number() default 7;

        String[] texts() default {"first", "second"};

        Class<?>[] types() default {First.class, Second.class};

        Kind[] kinds() default {};

        Named[] nameds() default {@Named("in an array")};

        int[] numbers() default {1};
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Uses {
        Class<?> value();
    }

    @Retention(RetentionPolicy.RUNTIME)
    @Inherited
    @interface Down {
        String value();
    }

    @Retention(RetentionPolicy.RUNTIME)
    @Repeatable(Tags.class)
    @interface Tag {
        String value();
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Tags {
        Tag[] value();
    }

    @Retention(RetentionPolicy.CLASS)
    @interface InTheFile {
        String value();
    }

    /**
     * The test deletes the class file of this type.
     */
    @Retention(RetentionPolicy.RUNTIME)
    @interface GoneType {
        String value();
    }

    /**
     * The test deletes this class file, too.
     */
    static class Gone {
    }

    // ---------- the programs ----------

    static class Values {

        @All(text = "written", type = Third.class)
        static class Written {
        }

        @All(kind = Kind.TWO, types = {}, texts = "one")
        static class Other {
        }

        public static void main(String[] args) {
            All all = Written.class.getAnnotation(All.class);
            annotation(all);
            text(all.text());
            type(all.type());
            kind(all.kind().made());
            named(all.named().value());
            number(all.number());
            texts(all.texts()[0]);
            texts(all.texts()[1]);
            types(all.types()[0]);
            types(all.types()[1]);
            kinds(all.kinds().length == 0 ? null : all.kinds()[0]);
            nameds(all.nameds()[0].value());
            numbers(all.numbers());
            All other = Other.class.getAnnotation(All.class);
            otherText(other.text());
            otherKind(other.kind().made());
            otherTexts(other.texts()[0]);
            otherTypes(other.types().length == 0 ? null : other.types()[0]);
        }

        static void annotation(Object o) {
            note("annotation", o);
        }

        static void text(Object o) {
            note("text", o);
        }

        static void type(Object o) {
            note("type", o);
        }

        static void kind(Object o) {
            note("kind", o);
        }

        static void named(Object o) {
            note("named", o);
        }

        static void number(Object o) {
            note("number", o);
        }

        static void texts(Object o) {
            note("texts", o);
        }

        static void types(Object o) {
            note("types", o);
        }

        static void kinds(Object o) {
            note("kinds", o);
        }

        static void nameds(Object o) {
            note("nameds", o);
        }

        static void numbers(Object o) {
            note("numbers", o);
        }

        static void otherText(Object o) {
            note("otherText", o);
        }

        static void otherKind(Object o) {
            note("otherKind", o);
        }

        static void otherTexts(Object o) {
            note("otherTexts", o);
        }

        static void otherTypes(Object o) {
            note("otherTypes", o);
        }
    }

    /**
     * Each element has an annotation of the same type with another text.
     */
    static class Elements {

        @Named("on the class")
        static class Holder {

            @Named("on the field")
            Object field;

            @Named("on the other field")
            Object other;

            @Named("on the constructor")
            Holder() {
            }

            @Named("on the method")
            void method(@Named("on the parameter") Object parameter) {
            }
        }

        record Pair(@Named("on the component") Object first) {
        }

        public static void main(String[] args) throws Exception {
            ofClass(Holder.class.getAnnotation(Named.class).value());
            ofField(Holder.class.getDeclaredField("field").getAnnotation(Named.class).value());
            ofConstructor(Holder.class.getDeclaredConstructor().getAnnotation(Named.class).value());
            Method method = Holder.class.getDeclaredMethod("method", Object.class);
            ofMethod(method.getAnnotation(Named.class).value());
            ofParameterArray(((Named) method.getParameterAnnotations()[0][0]).value());
            ofParameter(method.getParameters()[0].getAnnotation(Named.class).value());
            ofComponent(Pair.class.getRecordComponents()[0].getAnnotation(Named.class).value());
            ofPackage(Mark.class.getPackage().getAnnotation(Mark.class).value());
        }

        static void ofClass(Object o) {
            note("ofClass", o);
        }

        static void ofField(Object o) {
            note("ofField", o);
        }

        static void ofConstructor(Object o) {
            note("ofConstructor", o);
        }

        static void ofMethod(Object o) {
            note("ofMethod", o);
        }

        static void ofParameterArray(Object o) {
            note("ofParameterArray", o);
        }

        static void ofParameter(Object o) {
            note("ofParameter", o);
        }

        static void ofComponent(Object o) {
            note("ofComponent", o);
        }

        static void ofPackage(Object o) {
            note("ofPackage", o);
        }
    }

    /**
     * Every way to ask, at a class that inherits.
     */
    static class Ways {

        @Down("from above")
        @Named("stays above")
        static class Above {
        }

        @Tag("first")
        @Tag("second")
        @InTheFile("not seen")
        static class Below extends Above {

            @Tag("alone")
            Object field;
        }

        public static void main(String[] args) throws Exception {
            Class<?> below = Below.class;
            inherited(below.getAnnotation(Down.class).value());
            notInherited(below.getAnnotation(Named.class));
            declared(below.getDeclaredAnnotation(Down.class));
            inTheFile(below.getAnnotation(InTheFile.class));
            for (Annotation each : below.getAnnotations()) {
                all(each);
            }
            for (Annotation each : below.getDeclaredAnnotations()) {
                allDeclared(each);
            }
            for (Tag each : below.getAnnotationsByType(Tag.class)) {
                byType(each.value());
            }
            for (Down each : below.getAnnotationsByType(Down.class)) {
                byTypeInherited(each.value());
            }
            for (Tag each : below.getDeclaredAnnotationsByType(Tag.class)) {
                byTypeDeclared(each.value());
            }
            for (Tag each : below.getAnnotation(Tags.class).value()) {
                contained(each.value());
            }
            Field field = below.getDeclaredField("field");
            for (Tag each : field.getAnnotationsByType(Tag.class)) {
                ofField(each.value());
            }
            AnnotatedElement element = field;
            throughTheInterface(element.getAnnotation(Tag.class).value());
            for (Annotation each : element.getAnnotations()) {
                allThroughTheInterface(((Tag) each).value());
            }
        }

        static void inherited(Object o) {
            note("inherited", o);
        }

        static void notInherited(Object o) {
            note("notInherited", o);
        }

        static void declared(Object o) {
            note("declared", o);
        }

        static void inTheFile(Object o) {
            note("inTheFile", o);
        }

        static void all(Object o) {
            note("all", o);
        }

        static void allDeclared(Object o) {
            note("allDeclared", o);
        }

        static void byType(Object o) {
            note("byType", o);
        }

        static void byTypeInherited(Object o) {
            note("byTypeInherited", o);
        }

        static void byTypeDeclared(Object o) {
            note("byTypeDeclared", o);
        }

        static void contained(Object o) {
            note("contained", o);
        }

        static void ofField(Object o) {
            note("ofField", o);
        }

        static void throughTheInterface(Object o) {
            note("throughTheInterface", o);
        }

        static void allThroughTheInterface(Object o) {
            note("allThroughTheInterface", o);
        }
    }

    static class Defaults {

        public static void main(String[] args) throws Exception {
            text(All.class.getDeclaredMethod("text").getDefaultValue());
            type(All.class.getDeclaredMethod("type").getDefaultValue());
            kind(All.class.getDeclaredMethod("kind").getDefaultValue());
            number(All.class.getDeclaredMethod("number").getDefaultValue());
            texts(((Object[]) All.class.getDeclaredMethod("texts").getDefaultValue())[0]);
            texts(((Object[]) All.class.getDeclaredMethod("texts").getDefaultValue())[1]);
            none(Named.class.getDeclaredMethod("value").getDefaultValue());
        }

        static void text(Object o) {
            note("text", o);
        }

        static void type(Object o) {
            note("type", o);
        }

        static void kind(Object o) {
            note("kind", o);
        }

        static void number(Object o) {
            note("number", o);
        }

        static void texts(Object o) {
            note("texts", o);
        }

        static void none(Object o) {
            note("none", o);
        }
    }

    /**
     * Two of the types that the annotations name have no class file.
     */
    static class Missing {

        @GoneType("not seen")
        @Uses(Gone.class)
        @Named("seen")
        static class Holder {
        }

        public static void main(String[] args) {
            for (Annotation each : Holder.class.getAnnotations()) {
                all(each);
            }
            text(Holder.class.getAnnotation(Named.class).value());
            try {
                value(Holder.class.getAnnotation(Uses.class).value());
            } catch (TypeNotPresentException e) {
                thrown(e);
                typeName(e.typeName());
                cause(e.getCause());
            }
        }

        static void all(Object o) {
            note("all", o);
        }

        static void text(Object o) {
            note("text", o);
        }

        static void value(Object o) {
            note("value", o);
        }

        static void thrown(Object o) {
            note("thrown", o);
        }

        static void typeName(Object o) {
            note("typeName", o);
        }

        static void cause(Object o) {
            note("cause", o);
        }
    }

    static class ObjectMethods {

        @Named("a")
        static class A {
        }

        @Named("b")
        static class B {
        }

        public static void main(String[] args) {
            Named a = A.class.getAnnotation(Named.class);
            Named b = B.class.getAnnotation(Named.class);
            type(a.annotationType());
            text(a.toString() == null ? null : "some text");
            equal(a.equals(b) ? new First() : new Second());
            hash(a.hashCode() == 0 ? new First() : new Second());
        }

        static void type(Object o) {
            note("type", o);
        }

        static void text(Object o) {
            note("text", o);
        }

        static void equal(Object o) {
            note("equal", o);
        }

        static void hash(Object o) {
            note("hash", o);
        }
    }

    /**
     * What a library does with an annotation that names an adapter.
     */
    static class Adapter {

        interface Reads {
            Object read();
        }

        static class ReadsFirst implements Reads {
            @Override
            public Object read() {
                return new First();
            }
        }

        static class ReadsSecond implements Reads {
            @Override
            public Object read() {
                return new Second();
            }
        }

        @Uses(ReadsFirst.class)
        static class One {
        }

        @Uses(ReadsSecond.class)
        static class NotAsked {
        }

        public static void main(String[] args) throws Exception {
            Class<?> type = One.class.getAnnotation(Uses.class).value();
            Constructor<?> constructor = type.getDeclaredConstructor();
            read(((Reads) constructor.newInstance()).read());
        }

        static void read(Object o) {
            note("read", o);
        }
    }

    /**
     * The analysis does not know the class or the type that is asked for.
     */
    static class Unknown {

        @Named("found")
        static class Holder {
        }

        static String text(String... parts) {
            StringBuilder all = new StringBuilder();
            for (String part : parts) {
                all.append(part);
            }
            return all.toString();
        }

        @SuppressWarnings("unchecked")
        public static void main(String[] args) throws Exception {
            Class<?> holder = Class.forName(text("Annotated$", "Unknown$Holder"));
            ofClass(holder.getAnnotation(Named.class).value());
            Class<? extends Annotation> type =
                    (Class<? extends Annotation>) Class.forName(text("Annotated$", "Named"));
            asked(((Named) Holder.class.getAnnotation(type)).value());
        }

        static void ofClass(Object o) {
            note("ofClass", o);
        }

        static void asked(Object o) {
            note("asked", o);
        }
    }

    /**
     * An object of the annotation's proxy class whose handler is another one.
     */
    static class OwnHandler {

        @Named("by the class file")
        static class Holder {
        }

        public static void main(String[] args) {
            InvocationHandler handler = (proxy, method, arguments) -> "by the handler";
            Named own = (Named) Proxy.newProxyInstance(Annotated.class.getClassLoader(),
                    new Class<?>[]{Named.class}, handler);
            text(own.value());
            fromTheFile(Holder.class.getAnnotation(Named.class).value());
        }

        static void text(Object o) {
            note("text", o);
        }

        static void fromTheFile(Object o) {
            note("fromTheFile", o);
        }
    }

    /**
     * Classes that nothing names but a default value and the annotation of
     * a record component.
     */
    static class OnlyNamed {

        @ByDefault
        static class Holder {
        }

        record Pair(@OnComponent(OnlyByComponent.class) Object first) {
        }

        public static void main(String[] args) throws Exception {
            ByDefault holder = Holder.class.getAnnotation(ByDefault.class);
            byDefault(holder.value().getDeclaredConstructor().newInstance().read());
            inArray(((Reads) holder.array()[0].getDeclaredConstructor().newInstance()).read());
            OnComponent component = Pair.class.getRecordComponents()[0].getAnnotation(OnComponent.class);
            byComponent(component.value().getDeclaredConstructor().newInstance().read());
        }

        static void byDefault(Object o) {
            note("byDefault", o);
        }

        static void inArray(Object o) {
            note("inArray", o);
        }

        static void byComponent(Object o) {
            note("byComponent", o);
        }
    }

    /**
     * Default values that no direct call asks for.
     */
    static class IndirectDefaults {

        public static void main(String[] args) throws Exception {
            Function<Method, Object> asked = Method::getDefaultValue;
            byReference(asked.apply(All.class.getDeclaredMethod("type")));
            Supplier<Object> bound = All.class.getDeclaredMethod("text")::getDefaultValue;
            byBoundReference(bound.get());
            Method getter = Method.class.getMethod("getDefaultValue");
            byReflection(getter.invoke(All.class.getDeclaredMethod("kind")));
            try {
                missing(asked.apply(MissingDefault.class.getDeclaredMethod("value")));
            } catch (TypeNotPresentException e) {
                thrown(e);
                typeName(e.typeName());
            }
        }

        static void byReference(Object o) {
            note("byReference", o);
        }

        static void byBoundReference(Object o) {
            note("byBoundReference", o);
        }

        static void byReflection(Object o) {
            note("byReflection", o);
        }

        static void missing(Object o) {
            note("missing", o);
        }

        static void thrown(Object o) {
            note("thrown", o);
        }

        static void typeName(Object o) {
            note("typeName", o);
        }
    }

    /**
     * An element that is no object of the JDK: its own methods answer.
     */
    static class OwnElement {

        @Named("on the class")
        @Tag("first")
        @Tag("second")
        static class Holder {
        }

        static class Own implements AnnotatedElement {

            @Override
            public <T extends Annotation> T getAnnotation(Class<T> type) {
                return Holder.class.getAnnotation(type);
            }

            @Override
            public Annotation[] getAnnotations() {
                return Holder.class.getAnnotations();
            }

            @Override
            public Annotation[] getDeclaredAnnotations() {
                return Holder.class.getDeclaredAnnotations();
            }
        }

        public static void main(String[] args) {
            AnnotatedElement own = new Own();
            one(own.getAnnotation(Named.class).value());
            declared(own.getDeclaredAnnotation(Named.class).value());
            for (Tag each : own.getAnnotationsByType(Tag.class)) {
                byType(each.value());
            }
        }

        static void one(Object o) {
            note("one", o);
        }

        static void declared(Object o) {
            note("declared", o);
        }

        static void byType(Object o) {
            note("byType", o);
        }
    }

    /**
     * An element with type annotations, which the analysis does not know.
     */
    static class LeftOpen {

        public static void main(String[] args) {
            LeftOpen.class.getAnnotatedSuperclass().getAnnotations();
        }
    }

    /**
     * Annotations at the uses of types, which the JDK parses with code of its
     * own.
     */
    static class OnTypes {

        @Retention(RetentionPolicy.RUNTIME)
        @Target({ElementType.TYPE_USE, ElementType.TYPE_PARAMETER})
        @interface OnType {
            String value();

            Class<?> type() default First.class;
        }

        @Retention(RetentionPolicy.RUNTIME)
        @Target(ElementType.TYPE_USE)
        @interface OnField {
        }

        @Retention(RetentionPolicy.RUNTIME)
        @Target(ElementType.TYPE_USE)
        @interface OnComponentType {
        }

        @Retention(RetentionPolicy.CLASS)
        @Target(ElementType.TYPE_USE)
        @interface InTheFile {
        }

        static class Above {
        }

        static class Holder<@OnType("parameter") T> extends @OnType("superclass") Above {

            @OnField @InTheFile String field;

            @OnType(value = "result", type = Second.class) Object method() {
                return null;
            }
        }

        record Pair(@OnComponentType String one) {
        }

        public static void main(String[] args) throws Exception {
            superclass(Holder.class.getAnnotatedSuperclass().getAnnotation(OnType.class));
            parameter(Holder.class.getTypeParameters()[0].getAnnotations()[0]);
            field(Holder.class.getDeclaredField("field").getAnnotatedType().getAnnotations()[0]);
            component(Pair.class.getRecordComponents()[0].getAnnotatedType().getDeclaredAnnotations()[0]);
            OnType result = Holder.class.getDeclaredMethod("method").getAnnotatedReturnType()
                    .getAnnotation(OnType.class);
            text(result.value());
            type(result.type());
        }

        static void superclass(Object o) {
            note("superclass", o);
        }

        static void parameter(Object o) {
            note("parameter", o);
        }

        static void field(Object o) {
            note("field", o);
        }

        static void component(Object o) {
            note("component", o);
        }

        static void text(Object o) {
            note("text", o);
        }

        static void type(Object o) {
            note("type", o);
        }
    }

    /**
     * The test gives {@code ask} a class object whose class is not there.
     */
    static class Absent {

        @Named("there")
        static class Holder {
        }

        public static void main(String[] args) {
            ask(Holder.class);
        }

        static void ask(Class<?> type) {
            there(type.getAnnotation(Named.class).value());
            type.getAnnotations();
            type.getDeclaredAnnotationsByType(Named.class);
        }

        static void there(Object o) {
            note("there", o);
        }
    }
}
