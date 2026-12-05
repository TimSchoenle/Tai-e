import java.lang.reflect.Method;
import java.lang.reflect.RecordComponent;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;

/**
 * What the components of a record lead to (test ClassObjTest).
 */
public class Records {

    public static final Set<String> SEEN = new TreeSet<>();

    public static void hit(String name) {
        SEEN.add(name);
    }

    public static void main(String[] args) throws Exception {
        for (RecordComponent c : R.class.getRecordComponents()) {
            c.getAccessor().invoke(new R(new Component()));
        }
        for (RecordComponent c : R.class.getRecordComponents()) {
            invoke(c.getType().getDeclaredMethods());
        }
        for (RecordComponent c : G.class.getRecordComponents()) {
            invoke(((Class<?>) c.getGenericType()).getDeclaredMethods());
        }
        for (RecordComponent c : D.class.getRecordComponents()) {
            D.class.cast(c.getDeclaringRecord().getDeclaredConstructors()[0].newInstance(""));
        }
        reference(S.class.getRecordComponents()[0]);
    }

    static void reference(RecordComponent c) throws Exception {
        Function<RecordComponent, Method> accessor = RecordComponent::getAccessor;
        accessor.apply(c).invoke(new S(""));
    }

    static void invoke(Method[] methods) throws Exception {
        for (Method m : methods) {
            if (!m.isSynthetic()) {
                m.invoke(null);
            }
        }
    }

    static class Component {
        static void c() {
            hit("type");
        }
    }

    static class Generic {
        static void g() {
            hit("genericType");
        }
    }

    record R(Component component) {
        public Component component() {
            hit("accessor");
            return component;
        }

        public Component component(int other) {
            hit("neverOverload");
            return component;
        }
    }

    record G(Generic generic) {
    }

    record D(String text) {
        D {
            hit("declaringRecord");
        }
    }

    record S(String s) {
        public String s() {
            hit("reference");
            return s;
        }
    }
}
