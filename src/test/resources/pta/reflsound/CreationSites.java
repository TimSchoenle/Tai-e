import java.lang.reflect.Constructor;

/**
 * Reflective constructor calls for the options that rule out targets by the
 * code (ReflectionCreationTest). Run, it prints each constructor that really
 * runs under the name of the method that calls it.
 */
public class CreationSites {
    static class Pointer { }

    public static class One { public One(Pointer p) { System.out.println("One(Pointer)"); } }

    public static class OneOther { public OneOther(String s) { System.out.println("OneOther(String)"); } }

    public static class NoArg { public NoArg() { System.out.println("NoArg()"); } public NoArg(String s) { System.out.println("NoArg(String)"); } }

    public static class Box { public Box(Boolean b, Object o) { System.out.println("Box(Boolean,Object)"); } }

    public static class BoxPrim { public BoxPrim(boolean b, Object o) { System.out.println("BoxPrim(boolean,Object)"); } }

    public static class BoxNot { public BoxNot(String s, Object o) { System.out.println("BoxNot(String,Object)"); } }

    private static final Class<?>[] NO_CLASSES = new Class<?>[0];
    private static final Object[] NO_OBJECTS = new Object[0];
    static Class<?>[] changed = new Class<?>[0];
    static final Class<?>[] TWO;

    static { Class<?>[] t = new Class<?>[0]; if (NO_OBJECTS.length == 0) { t = new Class<?>[]{String.class}; } TWO = t; }

    static <T> Constructor<T> tested(Class<T> type) {
        for (Constructor c : type.getConstructors()) {
            Class[] p = c.getParameterTypes();
            if (p.length == 1 && p[0].equals(Pointer.class)) {
                return c;
            }
        }
        return null;
    }

    /** the test is there, but another path returns an untested constructor */
    static Constructor<?> half(Class<?> type) {
        for (Constructor<?> c : type.getConstructors()) {
            Class<?>[] p = c.getParameterTypes();
            if (p.length == 1 || p[0].equals(Pointer.class)) {
                return c;
            }
        }
        return null;
    }

    /** the array is changed before the test */
    static Constructor<?> stored(Class<?> type) {
        for (Constructor<?> c : type.getConstructors()) {
            Class<?>[] p = c.getParameterTypes();
            p[0] = Pointer.class;
            if (p.length == 1 && p[0].equals(Pointer.class)) {
                return c;
            }
        }
        return null;
    }

    /** the variable is changed after the test */
    static Constructor<?> other(Class<?> type) {
        for (Constructor<?> c : type.getConstructors()) {
            Class<?>[] p = c.getParameterTypes();
            if (p.length == 1 && p[0].equals(Pointer.class)) {
                c = OneOther.class.getConstructors()[0];
                return c;
            }
        }
        return null;
    }

    static void tested1(Class<?> k) throws Exception { Constructor<?> c = tested(k); if (c != null) c.newInstance(new Object[]{null}); }

    static void half1(Class<?> k) throws Exception { Constructor<?> c = half(k); if (c != null) c.newInstance(new Object[]{null}); }

    static void stored1(Class<?> k) throws Exception { Constructor<?> c = stored(k); if (c != null) c.newInstance(new Object[]{null}); }

    static void other1(Class<?> k) throws Exception { Constructor<?> c = other(k); if (c != null) c.newInstance(new Object[]{null}); }

    static void exact(Class<?> k) throws Exception { k.getConstructor(String.class).newInstance("x"); }

    static void empty(Class<?> k) throws Exception { k.getConstructor(NO_CLASSES).newInstance(NO_OBJECTS); }

    static void emptyArity(Constructor<?> c) throws Exception { c.newInstance(NO_OBJECTS); }

    static void notFinal(Class<?> k) throws Exception { k.getConstructor(changed).newInstance("x"); }

    static void twoDefs(Class<?> k) throws Exception { k.getConstructor(TWO).newInstance("x"); }

    static class Holder { static Object[] slot = new Object[0]; }

    static void fill() { Holder.slot = new Object[]{"x"}; }

    static void otherStore(Constructor<?> c) throws Exception { c.newInstance(Holder.slot); }

    static Boolean mayBeNull(boolean b) { return b ? null : Boolean.TRUE; }

    static void boxedNot(Constructor<?> c, boolean b, Object o) throws Exception {
        Object[] a = new Object[]{mayBeNull(b), o};
        c.newInstance(a);
    }

    static boolean flag;

    /** a jump over the test reaches the return */
    static Constructor<?> skipped(Class<?> type) {
        for (Constructor<?> c : type.getConstructors()) {
            Class<?>[] p = c.getParameterTypes();
            if (!flag || (p.length == 1 && p[0].equals(Pointer.class))) {
                return c;
            }
        }
        return null;
    }

    static Constructor<?> negated(Class<?> type) {
        for (Constructor<?> c : type.getConstructors()) {
            Class<?>[] p = c.getParameterTypes();
            if (p.length == 1 && !p[0].equals(Pointer.class)) {
                return c;
            }
        }
        return null;
    }

    static Constructor<?> twoReturns(Class<?> type) {
        for (Constructor<?> c : type.getConstructors()) {
            Class<?>[] p = c.getParameterTypes();
            if (p.length == 1 && p[0].equals(Pointer.class)) {
                return c;
            }
        }
        Constructor<?> first = type.getConstructors()[0];
        return first;
    }

    static void skipped1(Class<?> k) throws Exception { Constructor<?> c = skipped(k); if (c != null) c.newInstance(new Object[]{null}); }

    static void negated1(Class<?> k) throws Exception { Constructor<?> c = negated(k); if (c != null) c.newInstance(new Object[]{null}); }

    static void twoReturns1(Class<?> k) throws Exception { Constructor<?> c = twoReturns(k); if (c != null) c.newInstance(new Object[]{null}); }

    /** the constructor comes out of a field, so a call the analysis misses adds nothing to it */
    static class FieldHolder {
        Constructor<?> c;

        Object make(Object[] a) throws Exception { return c.newInstance(a); }
    }

    /** a name the analysis does not know: the call has no edge */
    static String computed(String s) { return new StringBuilder(s).reverse().toString(); }

    static void field1(Class<?> k) throws Exception {
        FieldHolder h = new FieldHolder();
        h.c = k.getConstructors()[0];
        Object[] two = new Object[]{"x", "y"};
        try { h.make(new Object[]{"x"}); } catch (IllegalArgumentException e) { }
        java.lang.reflect.Method m = FieldHolder.class.getDeclaredMethod(computed("ekam"), Object[].class);
        m.invoke(h, (Object) two);
    }

    static Object hidden(Constructor<?> c, Object[] a) throws Exception { return c.newInstance(a); }

    /** what the premise of reflection-caller-arguments is about */
    static void hidden1(Class<?> k) throws Exception {
        try { hidden(k.getConstructors()[0], new Object[]{"x"}); } catch (IllegalArgumentException e) { }
        CreationSites.class.getDeclaredMethod(computed("neddih"), Constructor.class, Object[].class)
                .invoke(null, k.getConstructors()[0], new Object[]{"x", "y"});
    }

    static Object copied(Constructor<?> c, Object[] a) throws Exception { return c.newInstance(a); }

    static void copied1(Class<?> k) throws Exception {
        Object[] one = new Object[]{"x"};
        copied(k.getConstructors()[0], java.util.Arrays.copyOf(one, 2));
    }

    /** the test sees the parameter types of the constructor of the pass before */
    static Constructor<?> stale(Constructor<?>[] all) {
        Class<?>[] p = new Class<?>[]{Pointer.class};
        for (Constructor<?> c : all) {
            int n = p.length;
            boolean same = p[0].equals(Pointer.class);
            p = c.getParameterTypes();
            if (n == 1 && same) {
                return c;
            }
        }
        return null;
    }

    /** as before, but the array has one definition */
    static Constructor<?> staleOne(Constructor<?>[] all) {
        int n = 1;
        boolean same = true;
        for (Constructor<?> c : all) {
            if (n == 1 && same) {
                return c;
            }
            Class<?>[] p = c.getParameterTypes();
            n = p.length;
            same = p[0].equals(Pointer.class);
        }
        return null;
    }

    static void stale1(Class<?> k) throws Exception { Constructor<?> c = stale(k.getConstructors()); if (c != null) c.newInstance(new Object[]{null}); }

    static void staleOne1(Class<?> k) throws Exception { Constructor<?> c = staleOne(k.getConstructors()); if (c != null) c.newInstance(new Object[]{null}); }

    static void exactNull(Class<?> k) throws Exception { k.getConstructor(Pointer.class).newInstance(new Object[]{null}); }

    static Object narrow(Constructor<?> c, Object[] a) throws Exception { return c.newInstance(a); }

    static Object wide(Constructor<?> c, Object[] a) throws Exception { return c.newInstance(a); }

    static Object reflected(Constructor<?> c, Object[] a) throws Exception { return c.newInstance(a); }

    static Object assigned(Constructor<?> c, Object[] a) throws Exception {
        if (a.length == 1) { a = new Object[]{"x", "y"}; }
        return c.newInstance(a);
    }

    static Object passed(Constructor<?> c, Object[] a) throws Exception { return c.newInstance(a); }

    static Object handled(Constructor<?> c, Object[] a) throws Exception { return c.newInstance(a); }

    static Object late(Constructor<?> c, Object[] a) throws Exception { return c.newInstance(a); }

    interface Two { void act(Constructor<?> c, Object[] a) throws Exception; }

    /** reached only through a constructor that another late site makes */
    public static class Late {
        public Late(Two t, String s) throws Exception { System.out.println("Late(Two,String)"); System.out.println("== late"); late(BoxNot.class.getConstructors()[0], new Object[]{"x", "y"}); }
    }

    static Object lateMaker(Constructor<?> c, Object[] a) throws Exception { return c.newInstance(a); }

    static void narrow1(Class<?> k) throws Exception { narrow(k.getConstructors()[0], new Object[]{null}); }

    static void wide1(Class<?> k) throws Exception {
        wide(k.getConstructors()[0], new Object[]{null});
        wide(k.getConstructors()[0], new Object[]{null, null});
    }

    static void wide2(Class<?> k) throws Exception { wide(k.getConstructors()[0], new Object[]{"x", "y"}); }

    static void reflected1(Class<?> k) throws Exception {
        reflected(k.getConstructors()[0], new Object[]{"x"});
    }

    static void reflected2(Class<?> k) throws Exception {
        CreationSites.class.getDeclaredMethod("reflected", Constructor.class, Object[].class)
                .invoke(null, k.getConstructors()[0], new Object[]{"x", "y"});
    }

    static void assigned1(Class<?> k) throws Exception { assigned(k.getConstructors()[0], new Object[]{"x"}); }

    static void passed1(Class<?> k, Object... a) throws Exception { passed(k.getConstructors()[0], a); }

    static void handled1(Class<?> k) throws Exception { handled(k.getConstructors()[0], new Object[]{"x"}); }

    static void handled2(Class<?> k) throws Exception { Two t = CreationSites::handled; t.act(k.getConstructors()[0], new Object[]{"x", "y"}); }

    static void late1(Class<?> k) throws Exception { late(k.getConstructors()[0], new Object[]{"x"}); }

    static void late2(Class<?> k) throws Exception { lateMaker(k.getConstructors()[0], new Object[]{null, null}); }

    static void proxy(Class<?> k) throws Exception {
        Act a = (Act) java.lang.reflect.Proxy.newProxyInstance(CreationSites.class.getClassLoader(), new Class<?>[]{Act.class}, (p, m, x) -> {
            System.out.println("proxied");
            return null;
        });
        a.run(k);
    }

    static void boxed(Constructor<?> c, boolean b, Object o) throws Exception {
        Object[] a = new Object[]{Boolean.valueOf(b), o};
        c.newInstance(a);
    }

    static Class<?>[] kinds() { return new Class<?>[]{One.class, OneOther.class, NoArg.class, Box.class, BoxPrim.class, BoxNot.class}; }

    interface Act { void run(Class<?> k) throws Exception; }

    static void all(String name, Act a) {
        System.out.println("== " + name);
        for (Class<?> k : kinds()) {
            try { a.run(k); } catch (Exception e) { }
        }
    }

    public static void main(String[] args) {
        all("tested1", k -> tested1(k));
        all("half1", k -> half1(k));
        all("stored1", k -> stored1(k));
        all("other1", k -> other1(k));
        all("exact", k -> exact(k));
        all("empty", k -> empty(k));
        all("emptyArity", k -> emptyArity(k.getConstructors()[0]));
        changed = new Class<?>[]{String.class};
        all("notFinal", k -> notFinal(k));
        all("twoDefs", k -> twoDefs(k));
        all("skipped1", k -> skipped1(k));
        all("negated1", k -> negated1(k));
        all("twoReturns1", k -> twoReturns1(k));
        all("stale1", k -> stale1(k));
        all("staleOne1", k -> staleOne1(k));
        all("copied", k -> copied1(k));
        all("make", k -> field1(k));
        all("hidden", k -> hidden1(k));
        all("exactNull", k -> exactNull(k));
        all("narrow", k -> narrow1(k));
        all("wide", k -> { wide1(k); });
        all("wide", k -> { wide2(k); });
        all("reflected", k -> reflected1(k));
        all("reflected", k -> reflected2(k));
        all("assigned", k -> assigned1(k));
        all("passed", k -> passed1(k, "x", "y"));
        all("handled", k -> handled1(k));
        all("handled", k -> handled2(k));
        all("late", k -> late1(k));
        System.out.println("== lateMaker");
        try { late2(Late.class); } catch (Exception e) { throw new RuntimeException(e); }
        fill();
        all("otherStore", k -> otherStore(k.getConstructors()[0]));
        all("boxedNot", k -> boxedNot(k.getConstructors()[0], true, null));
        all("boxed", k -> boxed(k.getConstructors()[0], true, null));
    }
}
