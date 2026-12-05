import java.lang.management.ManagementFactory;
import java.util.logging.LogManager;
import java.util.logging.LoggingMXBean;

/**
 * Brings ManagementFactoryHelper$LoggingMXBeanAccess and the two classes it
 * loads by name into the closed world; LoggingMXBeanAccessPlugin makes its
 * methods the entry points.
 */
public class ForNameModuleJdk {

    public static void main(String[] args) {
    }

    static Class<?>[] classes() {
        return new Class<?>[]{ManagementFactory.class, LogManager.class, LoggingMXBean.class};
    }
}
