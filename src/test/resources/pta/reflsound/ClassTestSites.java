/**
 * Class variables that a test looked at before they are stored. Each site has
 * a field of its own, so the field shows what the site gives.
 */
public class ClassTestSites {

    @interface Mark {
    }

    interface Face {
    }

    static class Plain {
    }

    static boolean flag;

    static Class<?> any() {
        return flag ? Mark.class : flag() ? Face.class : Plain.class;
    }

    static boolean flag() {
        return !flag;
    }

    // what the tests before the store tell

    static class ThrowsUnless {
        final Class<?> field;

        ThrowsUnless(Class<?> type) {
            if (!type.isAnnotation()) {
                throw new IllegalArgumentException();
            }
            this.field = type;
        }
    }

    /** The shape of the handler of annotations in the JDK. */
    static class ThrowsUnlessBoth {
        final Class<?> field;

        ThrowsUnlessBoth(Class<?> type) {
            Class<?>[] interfaces = type.getInterfaces();
            if (!type.isAnnotation() || interfaces.length != 1
                    || interfaces[0] != java.lang.annotation.Annotation.class) {
                throw new IllegalArgumentException("not an annotation type: " + type.getName());
            }
            this.field = type;
        }
    }

    static class Holder {
        Class<?> inBranch;
        Class<?> asInterface;
        Class<?> asBoth;
        Class<?> afterCheck;
        Class<?> afterConstructor;
        Class<?> afterPrivate;
        Class<?> afterNested;
        Class<?> ofLocal;
        Class<?> inLoop;

        Class<?> allOtherBranch;
        Class<?> allOnePath;
        Class<?> allOfAnother;
        Class<?> allUnused;
        Class<?> allInHandler;
        Class<?> allAssigned;
        Class<?> allAssignedInLoop;
        Class<?> allAfterTwoWays;
        Class<?> allAfterVirtual;
        Class<?> allAfterOneWay;
        Class<?> allAfterRecursion;
        Class<?> allBefore;
        Class<?> allNextRound;
        Class<?> allOtherTest;
        Class<?> allTwoStores;
        Class<?> allAfterJoined;
        Class<?> allAfterLoop;
    }

    static Class<?> inStatic;

    static final Holder HOLDER = new Holder();

    static void inBranch(Class<?> c) {
        if (c.isAnnotation()) {
            HOLDER.inBranch = c;
        }
    }

    static void asInterface(Class<?> c) {
        if (c.isInterface()) {
            HOLDER.asInterface = c;
        }
    }

    static void asBoth(Class<?> c) {
        if (c.isInterface()) {
            if (c.isAnnotation()) {
                HOLDER.asBoth = c;
            }
        }
    }

    static void inStatic(Class<?> c) {
        if (!c.isAnnotation()) {
            return;
        }
        inStatic = c;
    }

    static void ofLocal() {
        Class<?> c = any();
        if (c.isAnnotation()) {
            HOLDER.ofLocal = c;
        }
    }

    static void inLoop() {
        for (int i = 0; i < 9; ++i) {
            Class<?> c = any();
            if (!c.isAnnotation()) {
                continue;
            }
            HOLDER.inLoop = c;
        }
    }

    // methods that return only for some classes

    static void check(String what, Class<?> c) {
        if (!c.isAnnotation()) {
            throw new IllegalArgumentException(what);
        }
    }

    private void checkPrivate(Class<?> c) {
        checkNested(c);
    }

    static void checkNested(Class<?> c) {
        check("nested", c);
    }

    void checkVirtual(Class<?> c) {
        check("virtual", c);
    }

    static class NoCheck extends ClassTestSites {
        @Override
        void checkVirtual(Class<?> c) {
        }
    }

    static void checkOneWay(Class<?> c) {
        if (flag) {
            check("one way", c);
        }
    }

    static void checkTwoWays(Class<?> c) {
        if (flag) {
            check("one way", c);
            return;
        }
        flag = true;
    }

    static void checkRecursion(Class<?> c) {
        if (flag) {
            checkRecursion(c);
        }
    }

    /** Tests a class that its caller may not have. */
    static void checkJoined(Class<?> c) {
        if (flag) {
            c = any();
        }
        if (!c.isAnnotation()) {
            throw new IllegalArgumentException();
        }
    }

    static class ThrowsAfterLoop {
        ThrowsAfterLoop(Class<?> c) {
            while (flag()) {
                c = any();
            }
            if (!c.isAnnotation()) {
                throw new IllegalArgumentException();
            }
        }
    }

    static void afterCheck(Class<?> c) {
        check("static", c);
        HOLDER.afterCheck = c;
    }

    static void afterConstructor(Class<?> c) {
        new ThrowsUnlessBoth(c);
        HOLDER.afterConstructor = c;
    }

    static void afterPrivate(Class<?> c) {
        new ClassTestSites().checkPrivate(c);
        HOLDER.afterPrivate = c;
    }

    static void afterNested(Class<?> c) {
        checkNested(c);
        HOLDER.afterNested = c;
    }

    // stores that a class without the test reaches

    static void allOtherBranch(Class<?> c) {
        if (!c.isAnnotation()) {
            HOLDER.allOtherBranch = c;
        } else {
            HOLDER.allOtherBranch = c;
        }
    }

    static void allOnePath(Class<?> c) {
        if (flag || c.isAnnotation()) {
            HOLDER.allOnePath = c;
        }
    }

    static void allOfAnother(Class<?> c) {
        Class<?> other = any();
        if (other.isAnnotation()) {
            HOLDER.allOfAnother = c;
        }
    }

    static void allUnused(Class<?> c) {
        c.isAnnotation();
        HOLDER.allUnused = c;
    }

    static void allInHandler(Class<?> c) {
        try {
            check("handled", c);
        } catch (IllegalArgumentException e) {
            HOLDER.allInHandler = c;
        }
    }

    static void allAssigned(Class<?> c) {
        if (c.isAnnotation()) {
            c = any();
            HOLDER.allAssigned = c;
        }
    }

    static void allAssignedInLoop(Class<?> c) {
        if (!c.isAnnotation()) {
            return;
        }
        do {
            HOLDER.allAssignedInLoop = c;
            c = any();
        } while (flag);
    }

    static void allAfterTwoWays(Class<?> c) {
        checkTwoWays(c);
        HOLDER.allAfterTwoWays = c;
    }

    static void allAfterVirtual(ClassTestSites sites, Class<?> c) {
        sites.checkVirtual(c);
        HOLDER.allAfterVirtual = c;
    }

    static void allAfterOneWay(Class<?> c) {
        checkOneWay(c);
        HOLDER.allAfterOneWay = c;
    }

    static void allAfterRecursion(Class<?> c) {
        checkRecursion(c);
        HOLDER.allAfterRecursion = c;
    }

    static void allAfterJoined(Class<?> c) {
        checkJoined(c);
        HOLDER.allAfterJoined = c;
    }

    static void allAfterLoop(Class<?> c) {
        new ThrowsAfterLoop(c);
        HOLDER.allAfterLoop = c;
    }

    static void allBefore(Class<?> c) {
        HOLDER.allBefore = c;
        check("late", c);
    }

    /** The class of a round is stored after the test of the round before. */
    static void allNextRound() {
        boolean passed = false;
        for (int i = 0; i < 9; ++i) {
            Class<?> c = any();
            if (passed) {
                HOLDER.allNextRound = c;
            }
            passed = c.isAnnotation();
        }
    }

    static void allOtherTest(Class<?> c) {
        if (c.isAnnotationPresent(Deprecated.class) || !c.isArray()) {
            HOLDER.allOtherTest = c;
        }
    }

    static void allTwoStores(Class<?> c) {
        if (c.isAnnotation()) {
            HOLDER.allTwoStores = c;
        }
        if (flag) {
            HOLDER.allTwoStores = c;
        }
    }

    public static void main(String[] args) {
        flag = args.length > 0;
        for (int i = 0; i < 9; ++i) {
            try {
                all(any());
            } catch (IllegalArgumentException e) {
                flag = !flag;
            }
        }
    }

    static void all(Class<?> c) {
        inBranch(c);
        asInterface(c);
        asBoth(c);
        inStatic(c);
        ofLocal();
        inLoop();
        allOtherBranch(c);
        allOnePath(c);
        allOfAnother(c);
        allUnused(c);
        allInHandler(c);
        allAssigned(c);
        allAssignedInLoop(c);
        allAfterTwoWays(c);
        allAfterVirtual(flag ? new NoCheck() : new ClassTestSites(), c);
        allAfterOneWay(c);
        allAfterRecursion(c);
        allNextRound();
        allOtherTest(c);
        allTwoStores(c);
        allAfterJoined(c);
        allAfterLoop(c);
        allBefore(c);
        new ThrowsUnless(c);
        new ThrowsUnlessBoth(c);
        afterCheck(c);
        afterConstructor(c);
        afterPrivate(c);
        afterNested(c);
    }
}
