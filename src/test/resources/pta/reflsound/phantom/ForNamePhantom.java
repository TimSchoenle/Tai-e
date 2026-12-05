import sun.misc.Unsafe;

import java.lang.reflect.Array;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.Method;

/**
 * Compiled by the test, which then deletes FnPhantom.class. The class
 * constants make both classes classes of the world.
 */
public class ForNamePhantom {

    public static void main(String[] args) throws Exception {
        ClassLoader loader = ForNamePhantom.class.getClassLoader();
        missingByName();
        missingByLoader();
        missingByLoadClass(loader);
        presentByName();
        presentByLoader();
        presentByLoadClass(loader);
        phantomMethods();
        phantomMethod();
        phantomFields();
        phantomField();
        phantomConstructor();
        phantomConstructors();
        phantomNewInstance();
        phantomArray();
        phantomArrayMethods();
        phantomAllocate(null);
        phantomInvoke(phantomMethods());
        phantomMethodInvoke();
        presentMethods();
        presentMethod();
        presentFields();
        presentField();
        presentConstructor();
        presentConstructors();
        presentNewInstance();
        presentArray();
        presentArrayMethods();
        presentAllocate(null);
        presentInvoke(presentMethods());
    }

    static Class<?> missingByName() throws Exception {
        return Class.forName("FnPhantom");
    }

    static Class<?> missingByLoader() throws Exception {
        return Class.forName("FnPhantom", false, null);
    }

    static Class<?> missingByLoadClass(ClassLoader loader) throws Exception {
        return loader.loadClass("FnPhantom");
    }

    static Class<?> presentByName() throws Exception {
        return Class.forName("FnPresent");
    }

    static Class<?> presentByLoader() throws Exception {
        return Class.forName("FnPresent", false, null);
    }

    static Class<?> presentByLoadClass(ClassLoader loader) throws Exception {
        return loader.loadClass("FnPresent");
    }

    static Method[] phantomMethods() throws Exception {
        return FnPhantom.class.getMethods();
    }

    static Method phantomMethod() throws Exception {
        return FnPhantom.class.getMethod("fnLookedUp");
    }

    static Field[] phantomFields() throws Exception {
        return FnPhantom.class.getFields();
    }

    static Field phantomField() throws Exception {
        return FnPhantom.class.getDeclaredField("fnLookedUp");
    }

    static Constructor<?> phantomConstructor() throws Exception {
        return FnPhantom.class.getDeclaredConstructor();
    }

    static Constructor<?>[] phantomConstructors() throws Exception {
        return FnPhantom.class.getConstructors();
    }

    static Object phantomNewInstance() throws Exception {
        return FnPhantom.class.newInstance();
    }

    static Object phantomArray() throws Exception {
        return Array.newInstance(FnPhantom.class, 1);
    }

    static Method[] phantomArrayMethods() throws Exception {
        return FnPhantom[].class.getMethods();
    }

    static Object phantomAllocate(Unsafe unsafe) throws Exception {
        return unsafe.allocateInstance(FnPhantom.class);
    }

    static Object phantomInvoke(Method[] methods) throws Exception {
        return methods[0].invoke(null);
    }

    static Object phantomMethodInvoke() throws Exception {
        return phantomMethod().invoke(null);
    }

    static Method[] presentMethods() throws Exception {
        return FnPresent.class.getMethods();
    }

    static Method presentMethod() throws Exception {
        return FnPresent.class.getMethod("fnLookedUp");
    }

    static Field[] presentFields() throws Exception {
        return FnPresent.class.getFields();
    }

    static Field presentField() throws Exception {
        return FnPresent.class.getDeclaredField("fnLookedUp");
    }

    static Constructor<?> presentConstructor() throws Exception {
        return FnPresent.class.getDeclaredConstructor();
    }

    static Constructor<?>[] presentConstructors() throws Exception {
        return FnPresent.class.getConstructors();
    }

    static Object presentNewInstance() throws Exception {
        return FnPresent.class.newInstance();
    }

    static Object presentArray() throws Exception {
        return Array.newInstance(FnPresent.class, 1);
    }

    static Method[] presentArrayMethods() throws Exception {
        return FnPresent[].class.getMethods();
    }

    static Object presentAllocate(Unsafe unsafe) throws Exception {
        return unsafe.allocateInstance(FnPresent.class);
    }

    static Object presentInvoke(Method[] methods) throws Exception {
        return methods[0].invoke(null);
    }
}

class FnPhantom {
}

class FnPresent {
    static String fnLookedUp;

    public static void fnLookedUp() {
    }
}
