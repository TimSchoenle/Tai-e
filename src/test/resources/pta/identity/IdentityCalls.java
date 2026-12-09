/**
 * Option identity-call-passthrough (px/s118 cx2): calls to methods that
 * return a parameter unchanged (static, through super, nested, a null check
 * that throws, the second parameter), from two callers each with its own
 * object, next to methods that look alike but are not identities (the
 * parameter reassigned, two parameters returned, a value through a field, a
 * primitive) and an identity reached by a virtual call. The results drive
 * further calls, so a lost object would lose a call edge.
 */
public class IdentityCalls {

    public static void main(String[] args) {
        IdA a = new IdA();
        IdB b = new IdB();
        // a static identity, two callers
        Object ra = Ids.id(a);
        Object rb = Ids.id(b);
        ((Runnable) ra).run();
        ((Runnable) rb).run();
        // a null check that throws or returns its parameter
        Object ca = Ids.check(a, "a");
        Object cb = Ids.check(b, "b");
        ((Runnable) ca).run();
        ((Runnable) cb).run();
        // nested identities
        Object nested = Ids.id(Ids.check(a, "n"));
        ((Runnable) nested).run();
        // the second parameter
        Object second = Ids.second(a, b);
        ((Runnable) second).run();
        // not identities
        Object fresh = Ids.reassigned(a);
        Object fresh2 = Ids.reassigned(b);
        Object either = Ids.either(a, b, args.length > 0);
        Object either2 = Ids.either(b, a, args.length > 1);
        Object viaField = Ids.viaField(a);
        Object viaField2 = Ids.viaField(b);
        int n = Ids.number(args.length);
        // a super call to an identity, one more caller of it
        IdSub sub = new IdSub();
        Object sa = sub.superId(a);
        Object sc = sub.superFresh();
        ((Runnable) sa).run();
        ((Runnable) sc).run();
        // a virtual call to an identity, two callers
        IdBase base = new IdBase();
        Object va = base.vid(a);
        Object vb = base.vid(b);
        ((Runnable) va).run();
        // a virtual call with two targets, both identities
        IdBase two = args.length > 2 ? new IdBase() : new IdOther();
        Object ma = two.vid(a);
        Object mb = two.vid(b);
        ((Runnable) mb).run();
        // a virtual call with two targets, one of them no identity
        IdBase mixed = args.length > 3 ? new IdBase() : new IdMixed();
        Object ka = mixed.vid(a);
        ((Runnable) ka).run();
        PTAAssert.notEmpty(ra, rb, ca, cb, nested, second, fresh, either, viaField, sa, sc, va, vb,
                ma, mb, ka);
        PTAAssert.reachable("<IdA: void run()>", "<IdB: void run()>", "<IdC: void run()>",
                "<IdD: void run()>");
    }
}

class Ids {

    static Object cell;

    static Object id(Object x) {
        return x;
    }

    static Object check(Object x, String message) {
        if (x == null) {
            throw new NullPointerException(message);
        }
        return x;
    }

    static Object second(Object x, Object y) {
        return y;
    }

    static Object reassigned(Object x) {
        if (x instanceof IdA) {
            x = new IdC();
        }
        return x;
    }

    static Object either(Object x, Object y, boolean first) {
        if (first) {
            return x;
        }
        return y;
    }

    static Object viaField(Object x) {
        cell = x;
        return cell;
    }

    static int number(int i) {
        return i;
    }
}

class IdBase {

    Object vid(Object x) {
        return x;
    }

    Object self() {
        return this;
    }
}

class IdSub extends IdBase {

    Object superId(Object x) {
        return super.vid(x);
    }

    Object superFresh() {
        Object t = super.vid(new IdC());
        return t;
    }
}

class IdOther extends IdBase {

    Object vid(Object x) {
        return x;
    }
}

class IdMixed extends IdBase {

    Object vid(Object x) {
        return new IdD();
    }
}

class IdD implements Runnable {
    public void run() {
    }
}

class IdA implements Runnable {
    public void run() {
    }
}

class IdB implements Runnable {
    public void run() {
    }
}

class IdC implements Runnable {
    public void run() {
    }
}
