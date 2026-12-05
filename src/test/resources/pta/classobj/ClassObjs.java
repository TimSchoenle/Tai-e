import java.lang.invoke.TypeDescriptor;
import java.lang.reflect.Array;
import java.lang.reflect.Method;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;

/**
 * Classes found through other classes, each then asked for its methods. A
 * method that runs records its name (test ClassObjTest).
 */
public class ClassObjs {

    public static final Set<String> SEEN = new TreeSet<>();

    public static void hit(String name) {
        SEEN.add(name);
    }

    public static void main(String[] args) throws Exception {
        superclasses();
        interfaces();
        declaring();
        enclosing();
        nestHost();
        nestMembers();
        permitted();
        declared();
        inner();
        component();
        typeDescriptor();
        genericSuper();
        genericInterfaces();
        arrayElement();
        arrayType();
        unknownName(new String(new char[]{'U', 'n', 'k', 'n', 'o', 'w', 'n'}));
        unknownSuper(new String(new char[]{'U', 'n', 'k', 'n', 'o', 'w', 'n'}));
        reference();
        reflected();
        memberReference();
        memberName(new String(new char[]{'b'}));
    }

    // ---------- superclasses ----------

    static void superclasses() throws Exception {
        for (Class<?> c = SuperC.class; c != null; c = c.getSuperclass()) {
            for (Method m : c.getDeclaredMethods()) {
                if (m.isSynthetic()) {
                    continue; // of a coverage tool
                }
                m.invoke(new SuperC());
            }
            if (c.getSuperclass() == Object.class) {
                break;
            }
        }
    }

    static class SuperA {
        void a() {
            hit("superOfSuper");
        }
    }

    static class SuperB extends SuperA {
        void b() {
            hit("super");
        }
    }

    static class SuperC extends SuperB {
    }

    // ---------- interfaces ----------

    static void interfaces() throws Exception {
        for (Class<?> c : ImplementsI.class.getInterfaces()) {
            for (Method m : c.getDeclaredMethods()) {
                if (m.isSynthetic()) {
                    continue; // of a coverage tool
                }
                m.invoke(new ImplementsI());
            }
        }
    }

    interface I {
        default void i() {
            hit("interfaces");
        }
    }

    static class ImplementsI implements I {
    }

    // ---------- declaring and enclosing classes ----------

    static void declaring() throws Exception {
        invokeStatics(Declaring.Inner.class.getDeclaringClass());
    }

    static class Declaring {
        static class Inner {
        }

        static void d() {
            hit("declaring");
        }
    }

    static void enclosing() throws Exception {
        invokeEnclosing(new Enclosing().local());
    }

    static void invokeEnclosing(Object local) throws Exception {
        for (Method m : local.getClass().getEnclosingClass().getDeclaredMethods()) {
            if (m.isSynthetic()) {
                continue; // of a coverage tool
            }
            if (m.getParameterCount() == 0 && m.getReturnType() == void.class) {
                m.invoke(new Enclosing());
            }
        }
    }

    static class Enclosing {
        Object local() {
            return new Object() {
            };
        }

        void e() {
            hit("enclosing");
        }
    }

    // ---------- nests ----------

    static void nestHost() throws Exception {
        for (Method m : Host.Deep.Deeper.class.getNestHost().getDeclaredMethods()) {
            if (m.isSynthetic()) {
                continue; // of a coverage tool
            }
            if (m.getName().equals("h")) {
                m.setAccessible(true);
                m.invoke(null);
            }
        }
    }

    static void nestMembers() throws Exception {
        for (Class<?> c : Host.class.getNestMembers()) {
            if (c == Host.Deep.Deeper.class) {
                for (Method m : c.getDeclaredMethods()) {
                    if (m.isSynthetic()) {
                        continue; // of a coverage tool
                    }
                    m.setAccessible(true);
                    m.invoke(null);
                }
            }
        }
    }

    // ---------- permitted subclasses ----------

    static void permitted() throws Exception {
        for (Class<?> c : Sealed.class.getPermittedSubclasses()) {
            invokeStatics(c);
        }
    }

    sealed interface Sealed permits Permitted {
    }

    static final class Permitted implements Sealed {
        static void p() {
            hit("permitted");
        }
    }

    // ---------- declared classes ----------

    static void declared() throws Exception {
        for (Class<?> c : Declares.class.getDeclaredClasses()) {
            invokeStatics(c);
        }
    }

    static class Declares {
        static class Declared {
            static void d() {
                hit("declared");
            }
        }
    }

    static void inner() throws Exception {
        for (Class<?> c : InnerSub.class.getClasses()) {
            for (Method m : c.getMethods()) {
                if (m.getDeclaringClass() == InnerBase.Inner.class && !m.isSynthetic()) {
                    m.invoke(null);
                }
            }
        }
    }

    public static class InnerBase {
        public static class Inner {
            public static void i() {
                hit("inner");
            }
        }
    }

    public static class InnerSub extends InnerBase {
    }

    // ---------- component types ----------

    static void component() throws Exception {
        invokeStatics(Component[].class.getComponentType());
    }

    static class Component {
        static void c() {
            hit("component");
        }
    }

    static void typeDescriptor() throws Exception {
        TypeDescriptor.OfField<?> field = Described[].class;
        invokeStatics((Class<?>) field.componentType());
    }

    static class Described {
        static void d() {
            hit("typeDescriptor");
        }
    }

    static void arrayElement() throws Exception {
        Object[] array = (Object[]) Array.newInstance(ArrayElement[].class.getComponentType(), 1);
        array[0] = new ArrayElement();
        ((ArrayElement[]) array)[0].e();
    }

    static class ArrayElement {
        void e() {
            hit("arrayElement");
        }
    }

    // ---------- generic supertypes ----------

    static void genericSuper() throws Exception {
        invokeStatics((Class<?>) GenericSub.class.getGenericSuperclass());
    }

    static class GenericBase {
        static void g() {
            hit("genericSuper");
        }
    }

    static class GenericSub extends GenericBase {
    }

    static void genericInterfaces() throws Exception {
        invokeStatics((Class<?>) GenericImpl.class.getGenericInterfaces()[0]);
    }

    interface GenericI {
        static void g() {
            hit("genericInterface");
        }
    }

    static class GenericImpl implements GenericI {
    }

    // ---------- reported ----------

    static void arrayType() throws Exception {
        invoke(Array1.class.arrayType().getComponentType().getDeclaredMethods());
    }

    static class Array1 {
        static void a() {
            hit("arrayType");
        }
    }

    static void unknownName(String name) throws Exception {
        invoke(Class.forName("ClassObjs$" + name).getDeclaredMethods());
    }

    static void unknownSuper(String name) throws Exception {
        invoke(Class.forName("ClassObjs$" + name).getSuperclass().getDeclaredMethods());
    }

    static class UnknownBase {
        static void u() {
            hit("unknownSuper");
        }
    }

    static class Unknown extends UnknownBase {
        static void u() {
            hit("unknownName");
        }
    }

    static void reference() throws Exception {
        Function<Class<?>, Class<?>> superclass = Class::getSuperclass;
        invoke(superclass.apply(Referenced.class).getDeclaredMethods());
    }

    static class ReferencedBase {
        static void r() {
            hit("reference");
        }
    }

    static class Referenced extends ReferencedBase {
    }

    static void reflected() throws Exception {
        Method method = Class.class.getMethod("getSuperclass");
        Class<?> superclass = (Class<?>) method.invoke(Reflected.class);
        invoke(superclass.getDeclaredMethods());
    }

    static class ReflectedBase {
        static void r() {
            hit("reflected");
        }
    }

    static class Reflected extends ReflectedBase {
    }

    static void memberReference() throws Exception {
        Function<Class<?>, Method[]> methods = Class::getDeclaredMethods;
        invoke(methods.apply(MemberReferenced.class));
    }

    static class MemberReferenced {
        static void m() {
            hit("memberReference");
        }
    }

    static void memberName(String name) throws Exception {
        Named.class.getDeclaredMethod(name).invoke(null);
    }

    static class Named {
        static void b() {
            hit("memberName");
        }
    }

    // ---------- helpers: not called with the classes of two cases ----------

    static void invoke(Method[] methods) throws Exception {
        for (Method m : methods) {
            if (m.isSynthetic()) {
                continue; // of a coverage tool
            }
            m.invoke(null);
        }
    }

    static void invokeStatics(Class<?> c) throws Exception {
        for (Method m : c.getDeclaredMethods()) {
            if (m.isSynthetic()) {
                continue; // of a coverage tool
            }
            m.setAccessible(true);
            m.invoke(null);
        }
    }
}

class Host {

    static class Deep {
        static class Deeper {
            static void m() {
                ClassObjs.hit("nestMembers");
            }
        }
    }

    static void h() {
        ClassObjs.hit("nestHost");
    }
}
