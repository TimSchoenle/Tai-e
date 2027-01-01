import java.io.ObjectInputStream;
import java.io.Serializable;
import java.lang.reflect.Array;
import java.util.function.IntFunction;

/**
 * Fixture of ArrayReturnTypesTest: arguments that hold an array the analysis
 * knows and may get another one it does not know (the sinks useOpen...), and
 * arguments that are known in full (useKnown...). The body returns the A[]
 * and the B[] of all calls.
 */
public class OpenArguments {

    static class A {
    }

    static class B {
    }

    static class Held implements Serializable {

        Object[] filled;

        transient Object[] kept;
    }

    static Object[] known;

    static Object[] open;

    public static void main(String[] args) throws Exception {
        A[] a = new A[1];
        boolean some = args.length > 0;
        useB(grow(new B[1]));

        // a body the analysis does not read
        useOpenNative(grow(some ? a : unknown()));
        // the class of a new array comes from such a body
        useOpenClass(grow(some ? a : (Object[]) Array.newInstance(unknownClass(), 1)));
        // through the parameter of a body that hands it on
        useOpenParameter(handOn(some ? a : unknown()));
        // through a field
        open = a;
        open = unknown();
        useOpenField(grow(open));
        // an array inside another array
        Object[][] box = new Object[1][];
        box[0] = a;
        useOpenElement(grow(box[0]));

        // what a stream may fill, and what it may not
        new ObjectInputStream(System.in).readObject();
        Held held = new Held();
        held.filled = a;
        held.kept = a;
        useOpenStream(grow(held.filled));
        // the class of the elements of the elements of an array that is not known
        A[][] grid = some ? new A[1][1] : unknownGrid();
        useOpenTwoDown(grow(some ? a : (A[]) Array.newInstance(
                grid.getClass().getComponentType().getComponentType(), 1)));
        // the class of an array that is not known, for its elements
        A[] row = some ? a : unknownRow();
        useOpenOneUp(grow(some ? new A[1][] : (A[][]) Array.newInstance(row.getClass(), 1)));
        useKnownTransient(grow(held.kept));

        useKnownParameter(handOnKnown(a));
        known = a;
        useKnownField(grow(known));
        useKnownClass(grow((Object[]) Array.newInstance(a.getClass().getComponentType(), 2)));
        A[][] knownGrid = new A[1][1];
        useKnownTwoDown(grow(some ? a : (A[]) Array.newInstance(
                knownGrid.getClass().getComponentType().getComponentType(), 1)));
        useKnownClone(grow(a.clone()));
        IntFunction<A[]> maker = A[]::new;
        useKnownFunction(grow(maker.apply(1)));
        useKnownReturn(grow(made()));
    }

    static Object[] grow(Object[] a) {
        return a.length > 3 ? a : a.clone();
    }

    static Object[] handOn(Object[] a) {
        return grow(a);
    }

    static Object[] handOnKnown(Object[] a) {
        return grow(a);
    }

    static Object[] made() {
        return new A[2];
    }

    static native Object[] unknown();

    static native Class<?> unknownClass();

    static native A[][] unknownGrid();

    static native A[] unknownRow();

    static void useB(Object o) {
    }

    static void useOpenNative(Object o) {
    }

    static void useOpenClass(Object o) {
    }

    static void useOpenParameter(Object o) {
    }

    static void useOpenField(Object o) {
    }

    static void useOpenElement(Object o) {
    }

    static void useOpenStream(Object o) {
    }

    static void useOpenTwoDown(Object o) {
    }

    static void useOpenOneUp(Object o) {
    }

    static void useKnownTwoDown(Object o) {
    }

    static void useKnownTransient(Object o) {
    }

    static void useKnownParameter(Object o) {
    }

    static void useKnownField(Object o) {
    }

    static void useKnownClass(Object o) {
    }

    static void useKnownClone(Object o) {
    }

    static void useKnownFunction(Object o) {
    }

    static void useKnownReturn(Object o) {
    }
}
