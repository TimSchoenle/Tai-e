import java.util.function.Function;

/**
 * Twelve method references invoked at two call sites on one receiver
 * variable, so that the variable has 24 lambda invocations, more than a
 * hybrid set keeps in insertion order. Each callee of m0 stores the next
 * object into the field the receiver is read from, so new objects reach the
 * receiver variable after the invocations are known.
 */
public class LambdaManyInvocations {

    static Base holder;

    public static void main(String[] args) {
        holder = new C0();
        call(Base::m0);
        call(Base::m1);
        call(Base::m2);
        call(Base::m3);
        call(Base::m4);
        call(Base::m5);
        call(Base::m6);
        call(Base::m7);
        call(Base::m8);
        call(Base::m9);
        call(Base::m10);
        call(Base::m11);
    }

    static Object call(Function<Base, Object> f) {
        Base b = holder;
        f.apply(b);
        return f.apply(b);
    }
}

abstract class Base {

    Object m0() {
        return this;
    }

    Object m1() {
        return this;
    }

    Object m2() {
        return this;
    }

    Object m3() {
        return this;
    }

    Object m4() {
        return this;
    }

    Object m5() {
        return this;
    }

    Object m6() {
        return this;
    }

    Object m7() {
        return this;
    }

    Object m8() {
        return this;
    }

    Object m9() {
        return this;
    }

    Object m10() {
        return this;
    }

    Object m11() {
        return this;
    }
}

class C0 extends Base {

    Object m0() {
        LambdaManyInvocations.holder = new C1();
        return this;
    }
}

class C1 extends Base {

    Object m0() {
        LambdaManyInvocations.holder = new C2();
        return this;
    }
}

class C2 extends Base {

    Object m0() {
        LambdaManyInvocations.holder = new C3();
        return this;
    }
}

class C3 extends Base {

    Object m0() {
        return this;
    }
}
