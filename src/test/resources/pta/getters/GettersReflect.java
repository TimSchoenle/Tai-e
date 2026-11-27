/**
 * Option trivial-getters: a trivial getter called on objects made by
 * reflection. The reflection plugin gives such an object the context of the
 * method that makes it as its heap context, so under 1-obj the two objects
 * made in the contexts of two factories share one callee context of the
 * getter, which merges their fields; a load at the call site does not.
 */
public class GettersReflect {

    public static void main(String[] args) throws Exception {
        ReflectFactory f1 = new ReflectFactory();
        RBox r1 = f1.make(new RA());
        Object fromR1 = r1.get();
        ((Runnable) fromR1).run();
        ReflectFactory f2 = new ReflectFactory();
        RBox r2 = f2.make(new RB());
        Object fromR2 = r2.get();
        ((Runnable) fromR2).run();
        PTAAssert.notEmpty(fromR1, fromR2);
    }
}

class ReflectFactory {
    RBox make(Object v) throws Exception {
        RBox b = (RBox) Class.forName("RBox").newInstance();
        b.v = v;
        return b;
    }
}

class RBox {
    Object v;

    Object get() {
        return v;
    }
}

class RA implements Runnable {
    public void run() {
    }
}

class RB implements Runnable {
    public void run() {
    }
}
