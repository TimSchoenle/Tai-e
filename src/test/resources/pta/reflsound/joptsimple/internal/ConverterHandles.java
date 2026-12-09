package joptsimple.internal;

import java.lang.reflect.Method;
import java.util.function.BiFunction;
import java.util.function.Function;

/**
 * Method handle constants (RelayJoptLambdaNew, ConstructorHandleStopsTest).
 */
public final class ConverterHandles {

    private ConverterHandles() {
    }

    /**
     * A constructor reference of the converter, never called: an
     * invokedynamic whose bootstrap arguments hold a REF_newInvokeSpecial
     * handle of it.
     */
    public static Object make() {
        BiFunction<Method, Class<?>, ValueConverter> make = MethodInvokingValueConverter::new;
        return make;
    }

    /**
     * A static method reference: no constructor handle.
     */
    public static Object other() {
        Function<Object, String> other = String::valueOf;
        return other;
    }
}
