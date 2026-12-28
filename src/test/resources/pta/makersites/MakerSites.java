/**
 * Static helpers that make boxes; each sink takes what one box holds. Boxes
 * of one allocation site are apart only by the calls of their maker.
 */
public class MakerSites {

    static Box shared;

    public static void main(String[] args) {
        Box m1 = make();
        Box m2 = make();
        m1.content = new One();
        m2.content = new Two();
        sinkMade1(m1.content);
        sinkMade2(m2.content);
        Box s1 = makeSub();
        Box s2 = makeSub();
        s1.content = new One();
        s2.content = new Two();
        sinkSub1(s1.content);
        sinkSub2(s2.content);
        Box p1 = pass();
        Box p2 = pass();
        p1.content = new One();
        p2.content = new Two();
        sinkPassed1(p1.content);
        sinkPassed2(p2.content);
        Box c1 = ping(3);
        Box c2 = ping(3);
        c1.content = new One();
        c2.content = new Two();
        sinkCircle1(c1.content);
        sinkCircle2(c2.content);
        Box k1 = keep();
        Box k2 = keep();
        k1.content = new One();
        k2.content = new Two();
        sinkKept1(k1.content);
        sinkKept2(k2.content);
        Other o1 = other();
        Other o2 = other();
        o1.content = new One();
        o2.content = new Two();
        sinkOther1(o1.content);
        sinkOther2(o2.content);
        LibraryBox l1 = Library.make();
        LibraryBox l2 = Library.make();
        l1.content = new One();
        l2.content = new Two();
        sinkLibrary1(l1.content);
        sinkLibrary2(l2.content);
        sinkInside1(Library.first(new One()));
        sinkInside2(Library.second(new Two()));
    }

    static Box make() {
        return new Box();
    }

    static Box makeSub() {
        Box box = new SubBox();
        return box;
    }

    static Box pass() {
        return make();
    }

    static Box ping(int i) {
        return i == 0 ? new Box() : pong(i - 1);
    }

    static Box pong(int i) {
        return ping(i);
    }

    /**
     * No maker: what it allocates it does not return.
     */
    static Box keep() {
        if (shared == null) {
            shared = new Box();
        }
        return shared;
    }

    /**
     * Makes an object of a class that is not named.
     */
    static Other other() {
        return new Other();
    }

    static void sinkMade1(Object o) {
    }

    static void sinkMade2(Object o) {
    }

    static void sinkSub1(Object o) {
    }

    static void sinkSub2(Object o) {
    }

    static void sinkPassed1(Object o) {
    }

    static void sinkPassed2(Object o) {
    }

    static void sinkCircle1(Object o) {
    }

    static void sinkCircle2(Object o) {
    }

    static void sinkKept1(Object o) {
    }

    static void sinkKept2(Object o) {
    }

    static void sinkLibrary1(Object o) {
    }

    static void sinkLibrary2(Object o) {
    }

    static void sinkInside1(Object o) {
    }

    static void sinkInside2(Object o) {
    }

    static void sinkOther1(Object o) {
    }

    static void sinkOther2(Object o) {
    }
}

class Box {
    Object content;
}

class SubBox extends Box {
}

class Other {
    Object content;
}

class One {
}

class Two {
}
