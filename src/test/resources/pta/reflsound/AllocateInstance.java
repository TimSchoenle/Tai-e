/**
 * sun.misc.Unsafe.allocateInstance gives one object of each class of its
 * argument that the JVM allocates, without a constructor, and initializes
 * the class; an abstract class, an interface, a primitive type, an array
 * class and java.lang.Class give none (the JVM throws).
 */
public class AllocateInstance {

    static sun.misc.Unsafe unsafe;

    public static void main(String[] args) throws Exception {
        allocated();
        refused();
        initialized();
        Object first = oneObject();
        Object second = oneObjectAgain();
        PTAAssert.notEmpty(first);
        PTAAssert.equals(first, second);
        PTAAssert.sizeEquals(1, first, second);
        polluted(args);
        unknown(args);
    }

    // T1: an object of the class, whose methods are called on it and whose
    // fields hold what is stored into them
    static void allocated() throws Exception {
        AiFoo foo = (AiFoo) unsafe.allocateInstance(AiFoo.class);
        PTAAssert.notEmpty(foo);
        foo.m();
        PTAAssert.calls("<AiFoo: void m()>");
        foo.held = new AiHeld();
        AiHeld held = foo.held;
        PTAAssert.notEmpty(held);
        held.run();
        PTAAssert.calls("<AiHeld: void run()>");
    }

    // T3: no object of these (the JVM throws)
    static void refused() throws Exception {
        Object abstractClass = unsafe.allocateInstance(AiAbstract.class);
        Object iface = unsafe.allocateInstance(AiInterface.class);
        Object primitive = unsafe.allocateInstance(int.class);
        Object array = unsafe.allocateInstance(AiFoo[].class);
        Object classClass = unsafe.allocateInstance(Class.class);
        PTAAssert.sizeEquals(0, abstractClass, iface, primitive, array, classClass);
    }

    // T4: the class is initialized; only an array literal and getComponentType name it
    static void initialized() throws Exception {
        unsafe.allocateInstance(AiInitialized[].class.getComponentType());
        PTAAssert.reachable("<AiInit: void hit()>");
    }

    // T5: two calls give the same object
    static Object oneObject() throws Exception {
        return unsafe.allocateInstance(AiOne.class);
    }

    static Object oneObjectAgain() throws Exception {
        return unsafe.allocateInstance(AiOne.class);
    }

    // T7: one object per allocatable class of a merged class variable
    static void polluted(String[] args) throws Exception {
        Class<?> type = args.length == 0 ? AiFirst.class
                : args.length == 1 ? AiSecond.class
                : args.length == 2 ? AiAbstract.class
                : AiInterface.class;
        Object made = unsafe.allocateInstance(type);
        PTAAssert.sizeEquals(2, made);
    }

    // T6: an unknown class gives no known object; the call is reported
    static void unknown(String[] args) throws Exception {
        Object made = unsafe.allocateInstance(Class.forName(args[0]));
        PTAAssert.sizeEquals(0, made);
    }
}

class AiFoo {
    AiHeld held;

    void m() {
    }
}

class AiHeld {
    void run() {
    }
}

abstract class AiAbstract {
}

interface AiInterface {
}

class AiInitialized {
    static {
        AiInit.hit();
    }
}

class AiInit {
    static void hit() {
    }
}

class AiOne {
}

class AiFirst {
}

class AiSecond {
}
