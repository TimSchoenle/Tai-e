/**
 * Class variables that Marker.class.isAssignableFrom(c) looked at before
 * they are stored or handed on. A field whose name begins with "some" is
 * reached only by classes that pass, one that begins with "all" by every
 * class. The literal of Base stands for Sub, too, where getClass() gave it,
 * and that of Face for a class made at run time.
 */
class AssignableTestSites {

    interface Marker {
    }

    static class Marked implements Marker {
    }

    static class Base {
    }

    static class Sub extends Base implements Marker {
    }

    static class Plain {
    }

    interface Face {
    }

    /** Only a class made at run time could implement it. */
    interface Lonely {
    }

    static boolean flag;

    static Class<?> someInBranch;
    static Class<?> someAfterThrow;
    static Class<?> someAfterCheck;
    static Class<?> someArgument;
    static Class<?> someOfConstructor;
    static Class<?> someOfVirtual;
    static Class<?> someAssignedAndTested;
    static Class<?> someTestedTwice;

    static Class<?> lonely;
    static Class<?> anArrayToo;
    static Object made;
    static Object madeBefore;

    static Class<?> allTurnedRound;
    static Class<?> allOfAnother;
    static Class<?> allAssignedBetween;
    static Class<?> allTestOrFlag;
    static Class<?> allTestOrTest;
    static Class<?> allNotALiteral;
    static Class<?> allAssignedAfter;
    static Class<?> allOtherArgument;
    static Class<?> allArgumentBefore;
    static Class<?> allWhenFalse;
    static Class<?> allAfterWrap;

    static Class<?> any() {
        return switch ((int) System.nanoTime() & 15) {
            case 0 -> Marked.class;
            case 1 -> Base.class;
            case 2 -> Sub.class;
            case 3 -> Plain.class;
            case 4 -> Face.class;
            case 5 -> Marked[].class;
            case 6 -> Object.class;
            case 8 -> java.lang.reflect.Proxy.class;
            default -> Marker.class;
        };
    }

    static void inBranch(Class<?> c) {
        if (Marker.class.isAssignableFrom(c)) {
            someInBranch = c;
        }
    }

    static void afterThrow(Class<?> c) {
        check(c);
        someAfterCheck = c;
        if (!Marker.class.isAssignableFrom(c)) {
            throw new IllegalArgumentException(c.getName());
        }
        someAfterThrow = c;
    }

    static void check(Class<?> c) {
        if (!Marker.class.isAssignableFrom(c)) {
            throw new IllegalArgumentException(c.getName());
        }
    }

    static Class<?> wrap(Class<?> c) {
        return c == Plain.class ? Marked.class : c;
    }

    static void checkWrapped(Class<?> c) {
        if (flag) {
            c = wrap(c);
        }
        if (!Marker.class.isAssignableFrom(c)) {
            throw new IllegalArgumentException(c.getName());
        }
    }

    static void afterWrap(Class<?> c) {
        checkWrapped(c);
        allAfterWrap = c;
    }

    static void arguments(Class<?> c, Class<?> other) {
        takeAll(c);
        if (Marker.class.isAssignableFrom(c)) {
            takeSome(c);
            takeOther(c, other);
            new Taken(c);
            new AssignableTestSites().takeVirtual(c);
        }
    }

    static void takeAll(Class<?> c) {
        allArgumentBefore = c;
    }

    static void takeSome(Class<?> c) {
        someArgument = c;
    }

    static void takeOther(Class<?> c, Class<?> other) {
        allOtherArgument = other;
    }

    void takeVirtual(Class<?> c) {
        someOfVirtual = c;
    }

    static class Taken {
        Taken(Class<?> c) {
            someOfConstructor = c;
        }
    }

    static void assignedAndTested(Class<?> c) {
        if (!Marker.class.isAssignableFrom(c)) {
            c = any();
            if (!Marker.class.isAssignableFrom(c)) {
                return;
            }
        }
        someAssignedAndTested = c;
    }

    static void testedTwice(Class<?> c) {
        if (Marker.class.isAssignableFrom(c) || Marker.class.isAssignableFrom(c)) {
            someTestedTwice = c;
        }
    }

    static void lonely(Class<?> c) {
        if (Lonely.class.isAssignableFrom(c)) {
            lonely = c;
        }
    }

    static void anArrayToo(Class<?> c) {
        if (Cloneable.class.isAssignableFrom(c)) {
            anArrayToo = c;
        }
    }

    static void make(Class<?> c) {
        try {
            madeBefore = c.newInstance();
            if (Marker.class.isAssignableFrom(c)) {
                made = c.newInstance();
            }
        } catch (ReflectiveOperationException e) {
            flag = !flag;
        }
    }

    static void turnedRound(Class<?> c) {
        if (c.isAssignableFrom(Marker.class)) {
            allTurnedRound = c;
        }
    }

    static void ofAnother(Class<?> c, Class<?> other) {
        if (Marker.class.isAssignableFrom(other)) {
            allOfAnother = c;
        }
    }

    static void assignedBetween(Class<?> c) {
        boolean passes = Marker.class.isAssignableFrom(c);
        if (flag) {
            c = any();
        }
        if (passes) {
            allAssignedBetween = c;
        }
    }

    static void testOrFlag(Class<?> c) {
        if (Marker.class.isAssignableFrom(c) || flag) {
            allTestOrFlag = c;
        }
    }

    static void testOrTest(Class<?> c) {
        if (Marker.class.isAssignableFrom(c) || Plain.class.isAssignableFrom(c)) {
            allTestOrTest = c;
        }
    }

    static void notALiteral(Class<?> c, Class<?> bound) {
        if (bound.isAssignableFrom(c)) {
            allNotALiteral = c;
        }
    }

    static void assignedAfter(Class<?> c) {
        if (Marker.class.isAssignableFrom(c)) {
            if (flag) {
                c = any();
            }
            allAssignedAfter = c;
        }
    }

    static void whenFalse(Class<?> c) {
        if (Marker.class.isAssignableFrom(c)) {
            return;
        }
        allWhenFalse = c;
    }

    public static void main(String[] args) {
        for (int i = 0; i < 99; ++i) {
            flag = !flag;
            Class<?> c = any();
            inBranch(c);
            arguments(c, any());
            assignedAndTested(c);
            testedTwice(c);
            lonely(c);
            anArrayToo(c);
            make(c);
            turnedRound(c);
            ofAnother(c, any());
            assignedBetween(c);
            testOrFlag(c);
            testOrTest(c);
            notALiteral(c, any());
            assignedAfter(c);
            whenFalse(c);
            try {
                afterWrap(c);
            } catch (IllegalArgumentException e) {
                flag = !flag;
            }
            try {
                afterThrow(c);
            } catch (IllegalArgumentException e) {
                flag = !flag;
            }
        }
    }
}
