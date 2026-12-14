/**
 * Class variables that a checker looked at before they are handed on. Each
 * site has its own sink, so the sink's parameter shows what the site gives.
 */
public class ClassCheckerSites {

    static class Base {
    }

    static class A extends Base {
    }

    static class B {
    }

    static class C {
    }

    interface Sink {
        void take(Class<?> dispatched);
    }

    static class FirstSink implements Sink {
        @Override
        public void take(Class<?> dispatched) {
            kept = dispatched;
        }
    }

    static class SecondSink implements Sink {
        @Override
        public void take(Class<?> dispatched) {
            kept = dispatched;
        }
    }

    static boolean flag;
    static Class<?> kept;

    static Class<?> any() {
        return flag ? A.class : kept != null ? B.class : C.class;
    }

    // checkers

    static void check(Class<?> c) {
        if (c == null) {
            throw new IllegalArgumentException("null");
        }
        if (c != A.class && B.class != c) {
            throw new IllegalArgumentException(c.getName());
        }
    }

    static void checkByReturn(String what, Class<?> c) {
        if (c == A.class) {
            return;
        }
        throw new IllegalArgumentException(what);
    }

    /** Only one case returns without a look at the class. */
    static void checkSwitchCase(int kind, Class<?> c) {
        switch (kind) {
            case 1:
                kept = null;
                return;
            default:
                if (c != A.class) {
                    throw new IllegalArgumentException();
                }
        }
    }

    private void checkPrivate(Class<?> c) {
        check(c);
        if (c != A.class) {
            throw new IllegalArgumentException();
        }
    }

    void checkOverridable(Class<?> c) {
        if (c != A.class) {
            throw new IllegalArgumentException();
        }
    }

    static void checkSecondReturn(Class<?> c) {
        if (flag) {
            return;
        }
        if (c != A.class) {
            throw new IllegalArgumentException();
        }
    }

    static void checkReturnsInHandler(Class<?> c) {
        try {
            if (c != A.class) {
                throw new IllegalArgumentException();
            }
        } catch (IllegalArgumentException e) {
            kept = null;
        }
    }

    static void checkReturnsForNull(Class<?> c) {
        if (c != null && c != A.class) {
            throw new IllegalArgumentException();
        }
    }

    static void checkAssigned(Class<?> c) {
        if (flag) {
            c = A.class;
        }
        if (c != A.class) {
            throw new IllegalArgumentException();
        }
    }

    static void checkAnother(Class<?> c) {
        Class<?> other = any();
        if (other != A.class) {
            throw new IllegalArgumentException();
        }
    }

    static void checkSwitch(int kind, Class<?> c) {
        switch (kind) {
            case 1:
                if (c == A.class) {
                    break;
                }
                throw new IllegalArgumentException();
            case 2:
                throw new IllegalStateException();
            default:
                kept = null;
        }
    }

    // sinks

    static void sinkChecked(Class<?> checked) {
    }

    static void sinkByReturn(Class<?> byReturn) {
    }

    static void sinkPrivate(Class<?> byPrivate) {
    }

    static void sinkOverridable(Class<?> overridable) {
    }

    static void sinkSecondReturn(Class<?> secondReturn) {
    }

    static void sinkReturnsInHandler(Class<?> returnsInHandler) {
    }

    static void sinkReturnsForNull(Class<?> returnsForNull) {
    }

    static void sinkAssigned(Class<?> assigned) {
    }

    static void sinkAnother(Class<?> another) {
    }

    static void sinkSwitch(Class<?> bySwitch) {
    }

    static void sinkSwitchCase(Class<?> bySwitchCase) {
    }

    static void sinkCheckedOrNot(Class<?> checkedOrNot) {
    }

    static void sinkNotOrChecked(Class<?> notOrChecked) {
    }

    static void sinkReturned(Class<?> returned) {
    }

    static Class<?> same(Class<?> c) {
        return c;
    }

    static void sinkBefore(Class<?> before) {
    }

    static void sinkRedefined(Class<?> redefined) {
    }

    static void sinkJoined(Class<?> joined) {
    }

    static void sinkCaught(Class<?> caught) {
    }

    static void sinkLater(Class<?> later) {
    }

    // sites

    static void checked() {
        Class<?> c = any();
        check(c);
        sinkChecked(c);
    }

    static void byReturn() {
        Class<?> c = any();
        checkByReturn("byReturn", c);
        sinkByReturn(c);
    }

    void byPrivate() {
        Class<?> c = any();
        checkPrivate(c);
        sinkPrivate(c);
    }

    void overridable() {
        Class<?> c = any();
        checkOverridable(c);
        sinkOverridable(c);
    }

    static void secondReturn() {
        Class<?> c = any();
        checkSecondReturn(c);
        sinkSecondReturn(c);
    }

    static void returnsInHandler() {
        Class<?> c = any();
        checkReturnsInHandler(c);
        sinkReturnsInHandler(c);
    }

    static void returnsForNull() {
        Class<?> c = any();
        checkReturnsForNull(c);
        sinkReturnsForNull(c);
    }

    static void assigned() {
        Class<?> c = any();
        checkAssigned(c);
        sinkAssigned(c);
    }

    static void another() {
        Class<?> c = any();
        checkAnother(c);
        sinkAnother(c);
    }

    static void bySwitch(int kind) {
        Class<?> c = any();
        checkSwitch(kind, c);
        sinkSwitch(c);
    }

    static void bySwitchCase(int kind) {
        Class<?> c = any();
        checkSwitchCase(kind, c);
        sinkSwitchCase(c);
    }

    // one pair of variables with a filtered and an unfiltered flow

    static void checkedOrNot() {
        Class<?> c = any();
        if (flag) {
            check(c);
            sinkCheckedOrNot(c);
        } else {
            sinkCheckedOrNot(c);
        }
    }

    static void notOrChecked() {
        Class<?> c = any();
        if (flag) {
            sinkNotOrChecked(c);
        } else {
            check(c);
            sinkNotOrChecked(c);
        }
    }

    static void returned() {
        Class<?> c = any();
        check(c);
        Class<?> d = same(c);
        sinkReturned(d);
    }

    static void before() {
        Class<?> c = any();
        sinkBefore(c);
        check(c);
    }

    static void redefined() {
        Class<?> c = any();
        while (kept != null) {
            check(c);
            c = any();
            sinkRedefined(c);
        }
    }

    static void joined() {
        Class<?> c = any();
        if (flag) {
            check(c);
        }
        sinkJoined(c);
    }

    static void caught() {
        Class<?> c = any();
        try {
            check(c);
        } catch (IllegalArgumentException e) {
            kept = null;
        }
        sinkCaught(c);
    }

    static void later() {
        Class<?> c = any();
        check(c);
        kept = null;
        new Object().hashCode();
        sinkLater(c);
    }

    static void dispatched(Sink sink) {
        Class<?> c = any();
        check(c);
        sink.take(c);
    }

    public static void main(String[] args) {
        checked();
        byReturn();
        new ClassCheckerSites().byPrivate();
        new ClassCheckerSites().overridable();
        secondReturn();
        returnsInHandler();
        returnsForNull();
        assigned();
        another();
        bySwitch(args.length);
        bySwitchCase(args.length);
        checkedOrNot();
        notOrChecked();
        returned();
        before();
        redefined();
        joined();
        caught();
        later();
        dispatched(flag ? new FirstSink() : new SecondSink());
    }
}
