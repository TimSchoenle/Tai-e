/**
 * Fixture of MemberDoorTableTest (options probe-member-doors and
 * probe-largest-sites): three getter doors, the member array of
 * getDeclaredMethods in doorMethods (DOOR-METHODS, the two methods of
 * Target), the result of getDeclaredMethod in doorOne (DOOR-ONE, Target.a1,
 * which DOOR-METHODS gives too: which of the two gives it first is not
 * defined) and the result of getDeclaredField in doorField (DOOR-FIELD,
 * Target.f); pool mixes three allocation sites (NEW-1, NEW-2, NEW-3), a
 * lambda (LAMBDA, a mock allocated at an invokedynamic) and the meta
 * objects of DOOR-METHODS and DOOR-FIELD into the largest points-to set.
 */
class MemberDoors {

    static Object sink;

    public static void main(String[] args) throws Exception {
        sink = pool(args.length);
        sink = doorOne();
    }

    static Object[] doorMethods() {
        return Target.class.getDeclaredMethods(); // DOOR-METHODS
    }

    static Object doorOne() throws Exception {
        return Target.class.getDeclaredMethod("a1"); // DOOR-ONE
    }

    static Object doorField() throws Exception {
        return Target.class.getDeclaredField("f"); // DOOR-FIELD
    }

    static Object pool(int i) throws Exception {
        Object o;
        if (i == 0) {
            o = new Target(); // NEW-1
        } else if (i == 1) {
            o = new Target(); // NEW-2
        } else if (i == 2) {
            o = new Other(); // NEW-3
        } else if (i == 3) {
            o = doorMethods()[0];
        } else if (i == 4) {
            o = (Runnable) () -> { }; // LAMBDA
        } else {
            o = doorField();
        }
        return o;
    }
}

class Target {

    int f;

    void a1() {
    }

    void a2() {
    }
}

class Other {
}
