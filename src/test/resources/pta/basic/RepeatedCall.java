/**
 * The same calls met again in other contexts, by receivers of the type before and of another one.
 */
class RepeatedCall {

    interface Shape {
        Object name();
    }

    static class Plain implements Shape {
        public Object name() {
            return new Object();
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

    public static void main(String[] args) {
        Object r1 = use(new Plain());
        Object r2 = use(new Plain());
        Object r3 = use(new Round());
        Object r4 = use(new Round());
        Object r5 = use(new Flat());
        Object r6 = use(new Plain());
        Object r7 = useClass(new Round());
        Object r8 = useClass(new Round());
        Object r9 = useClass(new Flat());
        Object r10 = useClass(null);
    }

    static Object use(Shape s) {
        Object name = s.name();
        return name;
    }

    static Object useClass(Plain p) {
        Object name = p.name();
        return use(p);
    }
}
