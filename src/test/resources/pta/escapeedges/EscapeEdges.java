import java.lang.reflect.Field;
import java.lang.reflect.Member;
import java.lang.reflect.Method;

/**
 * Fixture of EscapeEdgeTableTest (option probe-escape-edges). The test plugin
 * EscapeEdgeFixturePlugin puts three member mock objects (allocations m1, m2,
 * m3) and one Method-typed mock object that is no member into seedMethods,
 * and one member mock object (allocation f1) into seedFields. Member-typed
 * pointers pass them on to pointers of other declared types: a parameter of
 * type Object (TAKE, called twice), a static field of type Object (ANY), a parameter of
 * type Member (MEMBER), an Object[] array (ARR); keep(Method) takes them as
 * a member type (no row). back(Object) casts them back to Method (a return
 * row). The Method[] array of MS escapes to the Object[] parameter xs
 * (ARRAY-ESCAPE) and is cast back to Method[] in takeArray (array tables).
 * With call hubs, t.take(fields) reaches two callees through the
 * hub's argument relay (HUB).
 */
class EscapeEdges {

    static Method seedMethods;

    static Field seedFields;

    static Object any;

    static Taker taker;

    Object f1;

    public static void main(String[] args) {
        Method methods = seedMethods;
        Field fields = seedFields;
        take(methods); // TAKE
        take(methods); // TAKE-2: a second context of take under 1-call
        any = methods; // ANY
        takeMember(methods); // MEMBER
        Object[] arr = new Object[1]; // ARR
        arr[0] = fields;
        keep(methods);
        Method back = back(any);
        keep(back);
        Method[] ms = new Method[1]; // MS
        ms[0] = methods;
        takeArray(ms); // ARRAY-ESCAPE
        taker = new TakerA();
        taker = new TakerB();
        Taker t = taker;
        t.take(fields); // HUB
    }

    static void take(Object p) {
    }

    static void takeMember(Member member) {
    }

    static void keep(Method kept) {
    }

    static void takeArray(Object[] xs) {
        Method[] again = (Method[]) xs;
        keepArray(again);
    }

    static void keepArray(Method[] keptArray) {
    }

    static Method back(Object o) {
        return (Method) o;
    }

    void m1() {
    }

    void m2() {
    }

    void m3() {
    }
}

interface Taker {
    void take(Object q);
}

class TakerA implements Taker {
    public void take(Object q) {
    }
}

class TakerB implements Taker {
    public void take(Object q) {
    }
}
