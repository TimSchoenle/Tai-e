import java.lang.instrument.Instrumentation;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.reflect.Method;
import java.util.HashMap;
import java.util.Map;
import java.util.Set;
import java.util.function.BiConsumer;
import javax.imageio.spi.IIORegistry;
import jdk.internal.module.Modules;

/**
 * Ways to add a service to module java.desktop that are no call statement of
 * the methods that add it.
 */
class ServiceUsesOpened {

    interface Added {
    }

    interface NoService {
    }

    static Module desktop() {
        return IIORegistry.class.getModule();
    }

    static void load() {
        Map<Class<?>, Object> map = new HashMap<>();
        map.put(NoService.class, "");
        IIORegistry.getDefaultInstance();
    }

    static class Handle {

        public static void main(String[] args) throws Throwable {
            load();
            MethodHandles.lookup().findVirtual(Module.class, "implAddUses",
                    MethodType.methodType(void.class, Class.class)).invoke(desktop(), NoService.class);
        }
    }

    static class Reflective {

        public static void main(String[] args) throws Exception {
            load();
            for (Method method : Module.class.getDeclaredMethods()) {
                method.invoke(desktop(), NoService.class);
            }
        }
    }

    static class ReflectiveStatic {

        public static void main(String[] args) throws Exception {
            load();
            for (Method method : Modules.class.getDeclaredMethods()) {
                method.invoke(null, desktop(), NoService.class);
            }
        }
    }

    static class Agent {

        static Instrumentation instrumentation;

        public static void main(String[] args) {
            load();
            instrumentation.redefineModule(desktop(), Set.of(), Map.of(), Map.of(), Set.of(NoService.class),
                    Map.of());
        }
    }

    /** {@code Module.addUses} adds only to the module of its caller. */
    static class OwnModule {

        public static void main(String[] args) throws Exception {
            load();
            for (Method method : Module.class.getMethods()) {
                method.invoke(ServiceUsesOpened.class.getModule(), NoService.class);
            }
        }
    }

    static class MethodReference {

        public static void main(String[] args) {
            load();
            BiConsumer<Module, Class<?>> adder = Modules::addUses;
            adder.accept(desktop(), Added.class);
        }
    }

    /** What a class of the JDK does with the service it was to load. */
    static class ClassCalls {

        public static void main(String[] args) throws Exception {
            Map<Class<?>, Object> map = new HashMap<>();
            map.put(Class.forName(args[0]), "");
            IIORegistry.getDefaultInstance();
            members(null);
        }

        static void members(Class<?> service) throws Exception {
            service.getDeclaredMethods();
            service.getSuperclass();
        }
    }
}
