/** Parts of an owner that its constructor does not make itself. */
class Makes {

    static class A {
    }

    static class B {
    }

    static class C {
    }

    static class Handler {
        final Box box = new Box();

        static Handler create() {
            return new Handler();
        }

        static Box nested() {
            return create().box;
        }
    }

    static class Bag {
        Box late;

        void fill() {
            late = Handler.nested();
        }
    }

    static class Creature {
        final Box own = makeOwn();
        final Handler handler = Handler.create();
        final Box nested = Handler.nested();
        final Bag bag = new Bag();
        final Handler second = Handler.create();

        Box makeOwn() {
            return new Box();
        }

        static Object run(Functions.Fn fn) {
            return fn.get();
        }

        Object ran() {
            return run(() -> new A());
        }

        Object ranOther() {
            return run(() -> new B());
        }
    }

    static class Player extends Creature {
    }

    public static void main(String[] args) {
        Creature player = new Player();
        Creature pig = new Creature();
        player.bag.fill();
        pig.bag.fill();
        fill(pig, new B());
        player.own.put(new A());
        player.handler.box.put(new A());
        player.nested.put(new A());
        player.bag.late.put(new A());
        player.second.box.put(new C());
        player.own.get().hashCode();
        player.handler.box.get().hashCode();
        player.nested.get().hashCode();
        player.bag.late.get().hashCode();
        player.handler.box.get().hashCode();
        player.ran().hashCode();
        player.ranOther();
    }

    static void fill(Creature creature, Object value) {
        creature.own.put(value);
        creature.handler.box.put(value);
        creature.nested.put(value);
        creature.bag.late.put(value);
    }
}
