/**
 * The fixture of option perf-receiver-runs: call() has many receiver objects
 * of two classes at each call site, some behind one shared callee: plain
 * calls, a getter, and a clone.
 */
class ManyReceivers {

    static Thing shared;

    static Thing balls;

    public static void main(String[] args) throws Exception {
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Crate();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Crate();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Crate();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Crate();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Crate();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Crate();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Ball();
        shared = new Crate();
        shared = new Ball();
        call();
        callBalls(new Ball());
        callBalls((Ball) shared);
    }

    static void call() throws Exception {
        Thing s = shared;
        s.area();
        s.self();
        s.content();
        s.copy();
        Runnable r = s::area;
        r.run();
    }

    static void callBalls(Ball b) {
        b.area();
        b.self();
        b.content();
    }
}

abstract class Thing implements Cloneable {

    Object content = new Object();

    abstract Object area();

    Thing self() {
        return this;
    }

    Object content() {
        return content;
    }

    Object copy() throws CloneNotSupportedException {
        return clone();
    }
}

class Ball extends Thing {
    Object area() {
        return new Object();
    }
}

class Crate extends Thing {
    Object area() {
        return this;
    }
}
