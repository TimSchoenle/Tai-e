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

    static Object byReflection() throws Exception {
        Method method = BoxedValues.class.getMethod("isRead");
        return method.invoke(null);
    }

    static Object ofVoidByReflection() throws Exception {
        Method method = BoxedValues.class.getMethod("nothing");
        return method.invoke(null);
    }
}
