package joptsimple.internal;

import java.lang.reflect.Method;

/**
 * A subclass of the converter, whose objects only a constructor handle makes
 * (RelayJoptHandleSub). It calls the second constructor, which the relay's
 * shape does not count, so the relay rule still holds.
 */
final class ConverterSub extends MethodInvokingValueConverter {

    ConverterSub(Method method) throws NoSuchMethodException {
        super(method, 0);
    }
}
