import java.lang.reflect.Method;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;

/**
 * Classes found through other classes, without any other class that the
 * analysis could take them from (test ClassObjTest).
 */
public class Alone {

    public static final Set<String> SEEN = new TreeSet<>();

    public static void hit(String name) {
        SEEN.add(name);
    }

    public static void main(String[] args) throws Exception {
        for (Method m : ((Class<?>) GenericSub.class.getGenericSuperclass()).getDeclaredMethods()) {
            if (!m.isSynthetic()) {
                m.invoke(null);
            }
        }
        for (Method m : ((Class<?>) GenericImpl.class.getGenericInterfaces()[0]).getDeclaredMethods()) {
            if (!m.isSynthetic()) {
                m.invoke(null);
            }
        }
        for (Class<?> c : InnerSub.class.getClasses()) {
            for (Method m : c.getDeclaredMethods()) {
                if (!m.isSynthetic()) {
                    m.invoke(null);
                }
            }
        }
        for (Method m : HostH.Deep.Deeper.class.getNestHost().getDeclaredMethods()) {
            if (!m.isSynthetic()) {
                m.invoke(null);
            }
        }
        for (Class<?> c : HostM.class.getNestMembers()) {
            for (Method m : c.getDeclaredMethods()) {
                if (!m.isSynthetic()) {
                    m.invoke(null);
                }
            }
        }
        Function<Class<?>, Class<?>> superclass = Class::getSuperclass;
        asked(superclass.apply(Referenced.class));
        Function<Class<?>, Class<?>[]> interfaces = Class::getInterfaces;
        askedElement(interfaces.apply(Referenced.class));
    }

    static void asked(Class<?> c) throws Exception {
        for (Method m : c.getDeclaredMethods()) {
            if (!m.isSynthetic()) {
                m.invoke(null);
            }
        }
    }

    static void askedElement(Class<?>[] classes) throws Exception {
        for (Method m : classes[0].getDeclaredMethods()) {
            if (!m.isSynthetic()) {
                m.invoke(null);
            }
        }
    }

    static class GenericBase {
        static void g() {
            hit("genericSuper");
        }
    }

    static class GenericSub extends GenericBase {
    }

    interface GenericI {
        static void g() {
            hit("genericInterface");
        }
    }

    static class GenericImpl implements GenericI {
    }

    public static class InnerBase {
        public static class Inner {
            static void i() {
                hit("inner");
            }
        }
    }

    public static class InnerSub extends InnerBase {
    }

    interface ReferencedI {
        static void r() {
            hit("askedElement");
        }
    }

    static class ReferencedBase {
        static void r() {
            hit("asked");
        }
    }

    static class Referenced extends ReferencedBase implements ReferencedI {
    }
}

class HostH {

    static class Deep {
        static class Deeper {
        }
    }

    static void h() {
        Alone.hit("nestHost");
    }
}

class HostM {

    static class Deep {
        static class Deeper {
            static void m() {
                Alone.hit("nestMembers");
            }
        }
    }
}
