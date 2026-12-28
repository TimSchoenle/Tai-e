import java.security.AccessController;
import java.security.PrivilegedAction;

/**
 * Values that move without a statement of a method, or with a statement that
 * stands in none, by rules of the solver itself.
 */
class SolverFlows {

    static Object seen;

    public static void main(String[] args) throws Exception {
        read(new Holder(new Kept()));
        same(new Same());
        chained(new Chain());
        cloned(new Object[]{new Element()});
        clonedObject(new Copyable());
        dispatched(args.length == 0 ? new First() : new Second(), new Argument());
        arrayCopied(new Copied());
        privileged(new Action());
        joined(new Named());
        nested();
        seen = new Finalized();
    }

    static void read(Holder holder) {
        Object value = holder.get();
        seen = value;
    }

    static void same(Same value) {
        Object result = identity(value);
        seen = result;
    }

    static Object identity(Object parameter) {
        return parameter;
    }

    static void chained(Chain receiver) {
        Chain result = receiver.self();
        seen = result;
    }

    static void cloned(Object[] array) {
        Object[] copy = array.clone();
        seen = copy[0];
    }

    static void clonedObject(Copyable value) throws CloneNotSupportedException {
        Object copy = value.copy();
        seen = copy;
    }

    static void dispatched(Base receiver, Argument argument) {
        Object result = receiver.take(argument);
        seen = result;
    }

    static void arrayCopied(Copied value) {
        Object[] from = {value};
        Object[] to = new Object[1];
        System.arraycopy(from, 0, to, 0, 1);
        seen = to[0];
    }

    static void privileged(PrivilegedAction<Object> action) {
        Object result = AccessController.doPrivileged(action);
        seen = result;
    }

    static void joined(Named named) {
        String text = "a" + named;
        seen = text;
    }

    static void nested() {
        Object[][] outer = new Object[1][1];
        Object[] inner = outer[0];
        seen = inner;
    }

    static final class Chain {

        Chain self() {
            return this;
        }
    }

    static class Holder {

        private final Object field;

        Holder(Object value) {
            field = value;
        }

        Object get() {
            return field;
        }
    }

    static class Copyable implements Cloneable {

        Object copy() throws CloneNotSupportedException {
            return clone();
        }
    }

    interface Base {

        Object take(Object parameter);
    }

    static class First implements Base {

        @Override
        public Object take(Object parameter) {
            seen = parameter;
            return new FirstResult();
        }
    }

    static class Second implements Base {

        @Override
        public Object take(Object parameter) {
            seen = parameter;
            return new SecondResult();
        }
    }

    static class Action implements PrivilegedAction<Object> {

        @Override
        public Object run() {
            return new ActionResult();
        }
    }

    static class Named {

        @Override
        public String toString() {
            seen = this;
            return "named";
        }
    }

    static class Finalized {

        @Override
        protected void finalize() {
            seen = this;
        }
    }

    static class Kept {
    }

    static class Same {
    }

    static class Element {
    }

    static class Argument {
    }

    static class Copied {
    }

    static class FirstResult {
    }

    static class SecondResult {
    }

    static class ActionResult {
    }
}
