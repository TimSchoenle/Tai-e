class Owners {

    static class A {
    }

    static class B {
    }

    static class C {
    }

    static class Stat {
        Object value;

        void set(Object value) {
            this.value = value;
        }

        Object get() {
            return value;
        }
    }

    /** One for all, as the maker of the stats of every creature. */
    static class Supplier {
        Stat make() {
            return new Stat();
        }
    }

    static final Supplier SHARED = new Supplier();

    static class Bag {
        final Box first = new Box();
        final Box second = new Box();
        final Shelf shelf = new Shelf();
        Stat stat;

        void fill() {
            stat = SHARED.make();
        }
    }

    static class Creature {
        final Bag bag = new Bag();
    }

    static class Player extends Creature {
    }

    static class Loop {
        final Box queue = Boxes.newBox();

        void add(Object task) {
            queue.put(task);
        }

        Object poll() {
            return queue.get();
        }
    }

    static class SoundLoop extends Loop {
    }

    static class GameLoop extends Loop {
    }

    public static void main(String[] args) {
        Creature player = new Player();
        Creature pig = new Creature();
        player.bag.first.put(new A());
        player.bag.second.put(new C());
        pig.bag.first.put(new B());
        (args.length > 0 ? player.bag.first : player.bag.second).get();
        player.bag.first.get().hashCode();
        player.bag.fill();
        pig.bag.fill();
        player.bag.stat.set(new A());
        pig.bag.stat.set(new B());
        player.bag.stat.get().hashCode();
        Loop sound = new SoundLoop();
        Loop game = new GameLoop();
        sound.add(new A());
        game.add(new B());
        (args.length > 0 ? sound : game).poll();
        sound.poll().hashCode();
        game.poll().hashCode();
        player.bag.shelf.put(new A());
        pig.bag.shelf.put(new B());
        player.bag.shelf.get().hashCode();
    }
}
