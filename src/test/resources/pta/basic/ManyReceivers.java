import java.util.function.Supplier;

/**
 * Many receivers of few types that meet the same calls in several variables: callees that are
 * inherited, a getter, a clone, a lambda without a callee and an array.
 */
class ManyReceivers {

    interface Shape {
        Object name();
    }

    static class Plain implements Shape, Cloneable {

        Object held = new Object();

        public Object name() {
            return this;
        }

        Object held() {
            return held;
        }

        public Object clone() throws CloneNotSupportedException {
            return super.clone();
        }
    }

    static class Round extends Plain {
        @Override
        public Object name() {
            return new String("round");
        }
    }

    static class Flat extends Plain {
    }

    static class Named extends Plain {
        @Override
        public Object name() {
            return held();
        }
    }

    static class Copied extends Flat {
        @Override
        Object held() {
            return new Object();
        }
    }

    public static void main(String[] args) throws CloneNotSupportedException {
        Plain[] all = {
                new Plain(), new Round(), new Flat(), new Named(), new Copied(),
                new Flat(), new Named(), new Copied(), new Plain(), new Round(),
                new Copied(), new Plain(), new Round(), new Flat(), new Named(),
                new Round(), new Flat(), new Named(), new Copied(), new Plain(),
                new Named(), new Copied(), new Plain(), new Round(), new Flat(),
                new Plain(), new Round(), new Flat(), new Named(), new Copied(),
                new Flat(), new Named(), new Copied(), new Plain(), new Round(),
                new Copied(), new Plain(), new Round(), new Flat(), new Named(),
                new Round(), new Flat(), new Named(), new Copied(), new Plain()
        };
        Object r1 = first(all[0]);
        Object r2 = second(all[1]);
        Object r3 = third(all[2]);
        Object r4 = first(all[3]);
        Object[] mixed = {all[4], all, args, (Supplier<Object>) () -> all, (Shape) () -> args};
        Object r5 = text(mixed[0]);
        Object r6 = textAgain(mixed[1]);
        if (mixed[2] instanceof Shape shape) {
            Object r7 = shape.name();
        }
    }

    static Object first(Plain p) throws CloneNotSupportedException {
        Object name = p.name();
        Object held = p.held();
        Object copy = p.clone();
        return second(p);
    }

    static Object second(Plain p) {
        Object name = p.name();
        return p.held();
    }

    static Object third(Shape s) {
        Object name = s.name();
        return name;
    }

    static Object text(Object o) {
        int hash = o.hashCode();
        return o.toString();
    }

    static Object textAgain(Object o) {
        return o.toString();
    }
}
