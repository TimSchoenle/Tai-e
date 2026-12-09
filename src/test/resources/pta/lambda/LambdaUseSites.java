import java.util.function.Supplier;

/**
 * Lambda objects at interface calls (option lambda-use-site-types). The test
 * plugin LambdaJoinPlugin adds an unfiltered flow from the first parameter of
 * join and joinG to the second, which each returns: so a receiver holds a
 * lambda object of an interface the call does not name, as an imprecise flow
 * of the analysis would. A method named *Ran is reached only if the lambda
 * calling it runs.
 */
class LambdaUseSites {

    interface Getter {
        Object get();
    }

    interface Runner {
        void run();
    }

    interface StringSupplier extends Supplier<String> {
        String get();
    }

    interface Taker<T> {
        void take(T t);
    }

    interface StringTaker {
        void take(String s);
    }

    /** Declares no take: javac adds no bridge to it, the lambda's class gets take(Object) by FLAG_BRIDGES. */
    interface BothTaker extends Taker<String>, StringTaker {
    }

    static Supplier<Object> join(Object a, Supplier<Object> b) {
        return b;
    }

    static Getter joinG(Object a, Getter b) {
        return b;
    }

    public static void main(String[] args) {
        wrongInterface();
        interfaceBridge();
        bridge();
        marker();
        chained();
    }

    /** Supplier.get on {supplier, getter}: a Getter lambda object is no Supplier. */
    static void wrongInterface() {
        Supplier<Object> supplier = () -> supplierRan();
        Getter getter = () -> wrongGetterRan();
        join(getter, supplier).get();
    }

    /**
     * Supplier.get()Object on a StringSupplier lambda object: javac puts the
     * bridge into StringSupplier as a default method, which calls get()String.
     */
    static void interfaceBridge() {
        StringSupplier ss = () -> interfaceBridgeRan();
        Supplier<String> s = ss;
        s.get();
    }

    /** Taker.take(Object) on a BothTaker lambda object runs the bridge of its class (altMetafactory FLAG_BRIDGES). */
    static void bridge() {
        BothTaker both = s -> bridgeRan();
        Taker<String> taker = both;
        taker.take("x");
    }

    /**
     * Runnable.run on a (Runnable & Runner) lambda object: javac makes Runner
     * the functional interface and Runnable a marker interface (FLAG_MARKERS).
     */
    static void marker() {
        Runnable r = (Runnable & Runner) () -> markerRan();
        r.run();
    }

    /** A method reference of Getter.get bound to {getter, supplier}. */
    static void chained() {
        Supplier<Object> supplier = () -> chainedSupplierRan();
        Getter getter = () -> chainedGetterRan();
        Supplier<Object> viaRef = joinG(supplier, getter)::get;
        viaRef.get();
    }

    static Object supplierRan() {
        return null;
    }

    static Object wrongGetterRan() {
        return null;
    }

    static String interfaceBridgeRan() {
        return null;
    }

    static String bridgeRan() {
        return null;
    }

    static void markerRan() {
    }

    static Object chainedSupplierRan() {
        return null;
    }

    static Object chainedGetterRan() {
        return null;
    }
}
