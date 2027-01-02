import java.lang.reflect.Method;
import java.util.function.IntSupplier;
import java.util.function.LongSupplier;
import java.util.function.Supplier;

/**
 * Calls that turn a primitive value into a reference. Each method below main
 * returns what one such call gives.
 */
class BoxedValues {

    double half = 0.5;

    public static void main(String[] args) throws Exception {
        ofStatic();
        ofInstance(new BoxedValues());
        ofReference();
        ofIdentity();
        ofFunctionCalledByFunction();
        widenedInBetween();
        ofPrimitiveResult();
        ofArgument();
        ofArgumentBehindCaptured("captured");
        ofArgumentOfConstructor();
        ofArgumentOfInstance(new BoxedValues());
        ofArgumentOfInnerFunction();
        ofArgumentWidenedInBetween();
        ofArgumentThroughTwo();
        ofArgumentBehindReceiver();
        ofArgumentInACircle();
        ofResultWidenedInBetween();
        byReflection();
        ofVoidByReflection();
    }

    static int number() {
        return 1;
    }

    static int same(int number) {
        return number;
    }

    static String text() {
        return new String("text");
    }

    double half() {
        return half;
    }

    public static boolean isRead() {
        return true;
    }

    public static void nothing() {
    }

    static Object ofStatic() {
        Supplier<Object> function = BoxedValues::number;
        return function.get();
    }

    static Object ofInstance(BoxedValues receiver) {
        Supplier<Object> function = receiver::half;
        return function.get();
    }

    static Object ofReference() {
        Supplier<Object> function = BoxedValues::text;
        return function.get();
    }

    static Object ofIdentity() {
        java.util.function.IntFunction<Object> function = BoxedValues::same;
        return function.apply(3);
    }

    static Object ofFunctionCalledByFunction() {
        IntSupplier inner = BoxedValues::number;
        Supplier<Object> function = inner::getAsInt;
        return function.get();
    }

    static Object widenedInBetween() {
        LongSupplier inner = BoxedValues::number;
        Supplier<Object> function = inner::getAsLong;
        return function.get();
    }

    static int ofPrimitiveResult() {
        IntSupplier function = BoxedValues::number;
        return function.getAsInt();
    }

    static Object given(Object argument) {
        return argument;
    }

    static Object givenSecond(String captured, Number argument) {
        return argument;
    }

    /** No class object of it is made, so no reflective call reaches its constructor. */
    static class Keeper {

        final Object kept;

        Keeper(Object kept) {
            this.kept = kept;
        }
    }

    static Object ofArgument() {
        java.util.function.IntFunction<Object> function = BoxedValues::given;
        return function.apply(4);
    }

    static Object ofArgumentBehindCaptured(String captured) {
        java.util.function.LongFunction<Object> function = number -> givenSecond(captured, number);
        java.util.function.DoubleFunction<Object> reference = BoxedValues::given;
        function.apply(5L);
        return reference.apply(5.0);
    }

    Object own(Object argument) {
        return argument;
    }

    static Object ofArgumentOfInstance(BoxedValues receiver) {
        java.util.function.IntFunction<Object> function = receiver::own;
        return function.apply(7);
    }

    static Object ofArgumentOfConstructor() {
        java.util.function.LongFunction<Keeper> function = Keeper::new;
        return function.apply(6L).kept;
    }

    /** One target per chain, so that no other call gives it a value. */
    static Object inner(Object argument) {
        return argument;
    }

    static Object widened(Object argument) {
        return argument;
    }

    static Object second(Object argument) {
        return argument;
    }

    static Object applied(Object argument) {
        return argument;
    }

    static Object inCircle(Object argument) {
        return argument;
    }

    /** The outer function boxes, the inner one takes the box. */
    static Object ofArgumentOfInnerFunction() {
        java.util.function.Function<Object, Object> inner = BoxedValues::inner;
        java.util.function.IntFunction<Object> function = inner::apply;
        return function.apply(8);
    }

    /** The int becomes a long first, so the box is a Long. */
    static Object ofArgumentWidenedInBetween() {
        java.util.function.Function<Object, Object> inner = BoxedValues::widened;
        java.util.function.LongFunction<Object> between = inner::apply;
        java.util.function.IntFunction<Object> function = between::apply;
        return function.apply(9);
    }

    /** The box goes on through a function that changes nothing. */
    static Object ofArgumentThroughTwo() {
        java.util.function.Function<Object, Object> inner = BoxedValues::second;
        java.util.function.Function<Object, Object> between = inner::apply;
        java.util.function.DoubleFunction<Object> function = between::apply;
        return function.apply(10.0);
    }

    interface Applier {

        Object apply(java.util.function.Function<Object, Object> function, char argument);
    }

    /** The inner function is the first argument, not a captured value. */
    static Object ofArgumentBehindReceiver() {
        Applier function = java.util.function.Function::apply;
        return function.apply(BoxedValues::applied, 'c');
    }

    /** By the points-to sets, the function calls itself. */
    static Object ofArgumentInACircle() {
        java.util.function.Function<Object, Object> inner = BoxedValues::inCircle;
        for (int i = 0; i < 3; ++i) {
            inner = inner::apply;
        }
        java.util.function.IntFunction<Object> function = inner::apply;
        return function.apply(11);
    }

    static Object ofResultWidenedInBetween() {
        IntSupplier inner = BoxedValues::number;
        LongSupplier between = inner::getAsInt;
        Supplier<Object> function = between::getAsLong;
        return function.get();
    }

    static Object byReflection() throws Exception {
        Method method = BoxedValues.class.getMethod("isRead");
        return method.invoke(null);
    }

    static Object ofVoidByReflection() throws Exception {
        Method method = BoxedValues.class.getMethod("nothing");
        return method.invoke(null);
    }
}
