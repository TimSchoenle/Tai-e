/**
 * Objects of classes with an empty finalize(), with one that does something,
 * and with one of them below the other.
 */
public class Finalizers {

    static Object seen;

    static class Without {
    }

    static class Empty {

        @Override
        protected void finalize() {
        }
    }

    static class BelowEmpty extends Empty {
    }

    static class Full {

        @Override
        protected void finalize() {
            seen = this;
        }
    }

    static class BelowFull extends Full {
    }

    static class EmptyBelowFull extends Full {

        @Override
        protected void finalize() {
        }
    }

    static class BelowEmptyBelowFull extends EmptyBelowFull {
    }

    static class FullBelowEmpty extends Empty {

        @Override
        protected void finalize() {
            seen = this;
        }
    }

    /** Does nothing, but its return is not the first instruction. */
    static class Idle {

        @Override
        protected void finalize() {
            int unused = 0;
        }
    }

    enum Constant {
        ONE
    }

    public static void main(String[] args) {
        new Without();
        new Empty();
        new BelowEmpty();
        new Full();
        new BelowFull();
        new EmptyBelowFull();
        new BelowEmptyBelowFull();
        new FullBelowEmpty();
        new Idle();
        Constant.ONE.name();
    }
}
