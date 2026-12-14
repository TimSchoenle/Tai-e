import java.util.Arrays;

/**
 * Fixture of ToArrayElementsTest (s120 fx50, fx51, fx52): Object.getClass() on
 * an array. In application and library code alike the class object of an
 * array is answered (its array type) only where the class makes a typed copy:
 * copy passes it to Arrays.copyOf, so its getClass is answered; main passes
 * it to useClass and Object.toString passes it only to Class.getName, so
 * their getClass stays unanswered. copyViaLocal and copyViaChain move the
 * class through locals, which the frontend folds away (answered);
 * copyViaLoop moves it out of a local with two definitions, which the IR
 * keeps as a Copy (answered); copyViaMerge merges it with another class in its
 * target (unanswered); copyWithAnotherClassUse also passes its local to
 * useClassW (unanswered).
 */
public class ArrayGetClass {

    static class S {
    }

    static class T {
    }

    static class U {
    }

    static class V {
    }

    static class W {
    }

    static class X {
    }

    static class Y {
    }

    static class Z {
    }

    public static void main(String[] args) {
        S[] s = new S[1];
        useClass(s.getClass());
        useCopy(copy(new T[] {new T()}));
        useString(new U[0].toString());
        useCopyLocal(copyViaLocal(new V[] {new V()}));
        useCopyChain(copyViaChain(new X[] {new X()}));
        copyWithAnotherClassUse(new W[] {new W()});
        useCopyLoop(copyViaLoop(new Y[] {new Y()}));
        useCopyMerge(copyViaMerge(new Z[] {new Z()}));
    }

    static Object[] copy(Object[] a) {
        return Arrays.copyOf(a, a.length, a.getClass());
    }

    static Object[] copyViaLocal(Object[] a) {
        Class<? extends Object[]> c = a.getClass();
        return Arrays.copyOf(a, a.length, c);
    }

    static Object[] copyViaChain(Object[] a) {
        Class<? extends Object[]> c = a.getClass();
        Class<? extends Object[]> d = c;
        return Arrays.copyOf(a, a.length, d);
    }

    static Object[] copyViaLoop(Object[] a) {
        // r holds only copies, never a itself
        Object[] r = null;
        Class<? extends Object[]> c = a.getClass();
        for (int i = 0; i < a.length; i++) {
            Class<? extends Object[]> d = c;
            r = Arrays.copyOf(a, a.length, d);
            c = r.getClass();
        }
        return r;
    }

    static Object[] copyViaMerge(Object[] a) {
        Class<? extends Object[]> c = a.getClass();
        Class<? extends Object[]> d = c;
        if (a.length == 0) {
            d = Object[].class;
        }
        return Arrays.copyOf(a, a.length, d);
    }

    static Object[] copyWithAnotherClassUse(Object[] a) {
        Class<? extends Object[]> c = a.getClass();
        useClassW(c);
        return Arrays.copyOf(a, a.length, c);
    }

    static void useClass(Object c) {
    }

    static void useClassW(Object c) {
    }

    static void useCopy(Object c) {
    }

    static void useCopyLocal(Object c) {
    }

    static void useCopyChain(Object c) {
    }

    static void useCopyLoop(Object c) {
    }

    static void useCopyMerge(Object c) {
    }

    static void useString(Object s) {
    }
}
