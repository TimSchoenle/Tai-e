import java.lang.management.ManagementFactory;
import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Method;
import java.rmi.Remote;
import java.rmi.server.RemoteCall;
import java.rmi.server.UnicastRemoteObject;
import java.util.Collections;
import java.util.HashMap;
import java.util.Map;
import java.util.logging.LogManager;
import java.util.logging.LoggingMXBean;

/**
 * Puts Method objects into a HashMap: the analysis merges the values of every
 * HashMap, so they reach the Method.invoke of UnicastServerRef#dispatch
 * (line 351 of JDK 25), whose map an exported UnicastServerRef holds (made
 * and called by reflection: java.rmi does not export its package), and of
 * ManagementFactoryHelper$LoggingMXBeanAccess#invoke (line 263; the plugin
 * DispatchInterfacePlugin brings that class in). The JDK fills those maps
 * only with public methods of interfaces (of LoggingMXBean at the second):
 * AccessibleObject.setAccessible(AccessibleObject[], boolean) (without option
 * reflection-rmi-dispatch-interface-methods that edge, from a JDK caller,
 * opens every member, and main's own call of the private Collections.swap
 * goes through), Object.hashCode and the static leak are dropped at both,
 * Runnable.run (Impl implements it) is kept at dispatch and LoggingMXBean's
 * getLoggerNames at the second; the private Hidden.secret (Impl implements
 * Hidden) is dropped at dispatch; Service (a remote interface) keeps its
 * static make, its default ping, base and the equals it inherits from Base
 * at dispatch. Not meant to run.
 */
public class DispatchInterfaceGuarded {

    public static void main(String[] args) throws Throwable {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        Map<String, Method> methods = new HashMap<>();
        methods.put("setAccessible", AccessibleObject.class.getMethod("setAccessible",
                AccessibleObject[].class, boolean.class));
        methods.put("hashCode", Object.class.getMethod("hashCode"));
        methods.put("leak", DispatchInterfaceGuarded.class.getMethod("leak"));
        methods.put("run", Runnable.class.getMethod("run"));
        methods.put("getLoggerNames", LoggingMXBean.class.getMethod("getLoggerNames"));
        methods.put("secret", Hidden.class.getDeclaredMethod("secret"));
        methods.put("make", Service.class.getMethod("make"));
        methods.put("ping", Service.class.getMethod("ping"));
        methods.put("base", Service.class.getMethod("base"));
        methods.put("equals", Service.class.getMethod("equals", Object.class));
        Class<?> refClass = Class.forName("sun.rmi.server.UnicastServerRef");
        Object ref = refClass.getConstructor(int.class).newInstance(0);
        Impl impl = new Impl();
        refClass.getMethod("exportObject", Remote.class, Object.class, boolean.class).invoke(ref, impl, null, false);
        refClass.getMethod("dispatch", Remote.class, RemoteCall.class).invoke(ref, impl, null);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
    }

    /**
     * Brings ManagementFactoryHelper$LoggingMXBeanAccess and the classes it
     * loads by name, and UnicastServerRef (which UnicastRemoteObject names),
     * into the closed world.
     */
    static Class<?>[] classes() {
        return new Class<?>[]{ManagementFactory.class, LogManager.class, LoggingMXBean.class,
            UnicastRemoteObject.class};
    }

    public static void leak() {
    }

    /** An interface with a private method, which getMethods never returns. */
    interface Hidden {

        private void secret() {
        }
    }

    /** An interface that redeclares equals of Object. */
    interface Base {

        void base();

        boolean equals(Object other);
    }

    /**
     * A remote interface with a static and a default method; it inherits
     * base and the redeclared equals from Base.
     */
    interface Service extends Remote, Base {

        static void make() {
        }

        default void ping() {
        }
    }

    /** A remote object; it also implements Runnable, Hidden and Service. */
    public static class Impl implements Remote, Runnable, Hidden, Service {

        public void base() {
        }

        @Override
        public boolean equals(Object other) {
            return other == this;
        }

        public void run() {
        }
    }
}
