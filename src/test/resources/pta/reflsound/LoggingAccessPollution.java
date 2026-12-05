import java.lang.management.ManagementFactory;
import java.lang.reflect.Method;
import java.util.HashMap;
import java.util.Map;
import java.util.logging.LogManager;
import java.util.logging.LoggingMXBean;

/**
 * Brings ManagementFactoryHelper$LoggingMXBeanAccess and the two classes it
 * loads by name into the closed world, like ForNameModuleJdk, and puts two
 * other Method objects into a HashMap: the analysis merges the values of
 * every HashMap of the JDK, so they reach the Method.invoke of
 * LoggingMXBeanAccess#invoke too.
 */
public class LoggingAccessPollution {

    public static void main(String[] args) {
    }

    static Class<?>[] classes() {
        return new Class<?>[]{ManagementFactory.class, LogManager.class, LoggingMXBean.class};
    }

    public static void leak() {
    }

    static void pollute() throws NoSuchMethodException {
        Map<String, Method> methods = new HashMap<>();
        methods.put("leak", LoggingAccessPollution.class.getMethod("leak"));
        methods.put("hashCode", Object.class.getMethod("hashCode"));
    }
}
