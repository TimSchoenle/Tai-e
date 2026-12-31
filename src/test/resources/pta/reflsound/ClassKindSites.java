import java.io.Serializable;

/**
 * Class variables that isEnum(), isArray() or isPrimitive() looked at before
 * they are stored or handed on. A field whose name begins with "enums",
 * "arrays" or "primitives" is reached only by classes that pass, one that
 * begins with "all" by every class.
 */
class ClassKindSites {

    interface Worn {
    }

    interface Face {
    }

    @interface Mark {
    }

    enum Color implements Worn {
        RED
    }

    /** The class of ROUND is no enum, its superclass is one. */
    enum Shape {
        ROUND {
            @Override
            int corners() {
                return 0;
            }
        };

        abstract int corners();
    }

    static class Plain {
    }

    static boolean flag;

    static Class<?> enumsInBranch;
    static Class<?> enumsAfterThrow;
    static Class<?> enumsArgument;
    static Class<?> enumsAnswerKept;
    static Class<?> enumsInLoop;
    static Class<?> enumsAssignedAndTested;
    static Class<?> arraysInBranch;
    static Class<?> primitivesInBranch;

    static Class<?> allFailed;
    static Class<?> allSecondDefinition;
    static Class<?> allNotDominated;
    static Class<?> allBothWays;
    static Class<?> allNextRound;
    static Class<?> allInHandler;
    static Class<?> allAnswerJoined;
    static Class<?> allOfAnother;
    static Class<?> allOtherArgument;

    static Class<?> any(int i) {
        return switch (i) {
            case 0 -> Color.class;
            case 1 -> Shape.class;
            case 2 -> Shape.ROUND.getClass();
            case 3 -> Worn.class;
            case 4 -> Face.class;
            case 5 -> Mark.class;
            case 6 -> Plain.class;
            case 7 -> Plain[].class;
            case 8 -> Color[].class;
            case 9 -> int[].class;
            case 10 -> int.class;
            case 11 -> void.class;
            case 12 -> Serializable.class;
            default -> Object.class;
        };
    }

    // reached only by classes that pass

    static void enumsInBranch(Class<?> c) {
        if (c.isEnum()) {
            enumsInBranch = c;
        }
    }

    static void enumsAfterThrow(Class<?> c) {
        if (!c.isEnum()) {
            throw new IllegalArgumentException();
        }
        enumsAfterThrow = c;
    }

    /** The shape of a reader that asks for the kind of a component. */
    static void enumsArgument(Class<?> c, Class<?> other) {
        if (c == int.class) {
            return;
        }
        if (c.isEnum()) {
            take(c, other);
        }
    }

    static void take(Class<?> c, Class<?> other) {
        enumsArgument = c;
        allOtherArgument = other;
    }

    static void enumsAnswerKept(Class<?> c) {
        boolean isEnum = c.isEnum();
        flag = !flag;
        if (isEnum) {
            enumsAnswerKept = c;
        }
    }

    static void enumsInLoop() {
        for (int i = 0; i < 14; ++i) {
            Class<?> c = any(i);
            if (!c.isEnum()) {
                continue;
            }
            enumsInLoop = c;
        }
    }

    static void enumsAssignedAndTested(Class<?> c) {
        if (flag) {
            c = any(3);
        }
        if (c.isEnum()) {
            enumsAssignedAndTested = c;
        }
    }

    static void arraysInBranch(Class<?> c) {
        if (c.isArray()) {
            arraysInBranch = c;
        }
    }

    static void primitivesInBranch(Class<?> c) {
        if (c.isPrimitive()) {
            primitivesInBranch = c;
        }
    }

    // reached by a class without the test, too

    static void allFailed(Class<?> c) {
        if (!c.isEnum()) {
            allFailed = c;
        }
    }

    static void allSecondDefinition(Class<?> c, int i) {
        if (c.isEnum()) {
            if (flag) {
                c = any(i);
            }
            allSecondDefinition = c;
        }
    }

    static void allNotDominated(Class<?> c) {
        if (flag || c.isEnum()) {
            allNotDominated = c;
        }
    }

    static void allBothWays(Class<?> c) {
        if (c.isEnum()) {
            flag = !flag;
        }
        allBothWays = c;
    }

    static void allNextRound() {
        Class<?> c = any(0);
        for (int i = 0; i < 14; ++i) {
            if (i > 0 || c.isEnum()) {
                allNextRound = c;
            }
            c = any(i);
        }
    }

    static void allInHandler(Class<?> c) {
        try {
            if (c.isEnum()) {
                flag = any(3) == c;
            }
            c.getName();
        } catch (RuntimeException e) {
            allInHandler = c;
        }
    }

    static void allAnswerJoined(Class<?> c) {
        boolean isEnum = flag;
        if (!isEnum) {
            isEnum = c.isEnum();
        }
        if (isEnum) {
            allAnswerJoined = c;
        }
    }

    static void allOfAnother(Class<?> c, Class<?> other) {
        if (other.isEnum()) {
            allOfAnother = c;
        }
    }

    public static void main(String[] args) {
        flag = args.length > 0;
        for (int i = 0; i < 14; ++i) {
            try {
                all(any(i), i);
            } catch (IllegalArgumentException e) {
                flag = !flag;
            }
        }
    }

    static void all(Class<?> c, int i) {
        enumsInBranch(c);
        enumsArgument(c, any(i + 1));
        enumsAnswerKept(c);
        enumsInLoop();
        enumsAssignedAndTested(c);
        arraysInBranch(c);
        primitivesInBranch(c);
        allFailed(c);
        allSecondDefinition(c, i);
        allNotDominated(c);
        allBothWays(c);
        allNextRound();
        allInHandler(c);
        allAnswerJoined(c);
        allOfAnother(c, any(i + 1));
        enumsAfterThrow(c);
    }
}
