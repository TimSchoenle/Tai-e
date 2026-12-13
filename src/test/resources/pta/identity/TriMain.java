import java.util.function.Function;
import java.util.function.Supplier;

/**
 * Options getter-inlining, identity-call-passthrough lambda and
 * lambda-use-site-types in one analysis (px/s118 mg3). The test plugin
 * TriJoinPlugin adds an unfiltered flow from the first parameter of join to
 * the second, which it returns, so the receiver of Supplier.get holds a
 * Getter lambda object, as an imprecise flow of the analysis would. A getter
 * result is the receiver of identity lambda calls whose arguments are getter
 * results; the results drive further calls.
 */
public class TriMain {

    interface Getter {
        Object get();
    }

    /**
     * May return null, so join is no identity method: the identity
     * passthrough would pass the argument b to the call's result and bypass
     * the plugin's flow into the parameter. (An array would filter the
     * Getter lambda object at the store.)
     */
    static Supplier<Object> join(Object a, Supplier<Object> b) {
        return a == null ? null : b;
    }

    public static void main(String[] args) throws Exception {
        TriA a = new TriA();
        TriB b = new TriB();
        Function<Object, Object> f = x -> x;
        TriBox boxA = new TriBox(a);
        TriBox boxB = new TriBox(b);
        TriBox fbox = new TriBox(f);
        // a getter result is the receiver of an identity lambda call,
        // getter results are its arguments
        Function<Object, Object> g = (Function<Object, Object>) fbox.get();
        Object ga = g.apply(boxA.get());
        Object gb = g.apply(boxB.get());
        ((Runnable) ga).run();
        ((Runnable) gb).run();
        // a Getter lambda object at Supplier.get
        Supplier<Object> supplier = () -> supplierRan();
        Getter getter = () -> wrongGetterRan();
        join(getter, supplier).get();
        // a getter on a reflectively allocated receiver (a mock object):
        // getter-inlining exact keeps its object context, all inlines it
        // (px/s118 mg4)
        TriRefl refl = (TriRefl) Class.forName("TriRefl").newInstance();
        refl.v = new TriA();
        Object fromRefl = refl.get();
        ((Runnable) fromRefl).run();
        PTAAssert.notEmpty(ga, gb);
        PTAAssert.reachable("<TriA: void run()>", "<TriB: void run()>");
    }

    static Object supplierRan() {
        return null;
    }

    static Object wrongGetterRan() {
        return null;
    }
}

class TriBox {

    private final Object v;

    TriBox(Object v) {
        this.v = v;
    }

    Object get() {
        return v;
    }
}

class TriRefl {

    Object v;

    Object get() {
        return v;
    }
}

class TriA implements Runnable {
    public void run() {
    }
}

class TriB implements Runnable {
    public void run() {
    }
}
