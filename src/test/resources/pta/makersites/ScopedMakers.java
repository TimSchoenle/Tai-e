/**
 * Every call of a maker comes from an instance method.
 */
public class ScopedMakers {

    public static void main(String[] args) {
        Room r1 = new Room();
        Room r2 = new Room();
        r1.fill(new One());
        r2.fill(new Two());
        sinkRoom1(r1.box.content);
        sinkRoom2(r2.box.content);
    }

    static void sinkRoom1(Object o) {
    }

    static void sinkRoom2(Object o) {
    }
}

class Room {
    Box box;

    void fill(Object content) {
        box = make();
        box.content = content;
    }

    static Box make() {
        return new Box();
    }
}
