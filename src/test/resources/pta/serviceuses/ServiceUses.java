import java.util.HashMap;
import java.util.Map;
import java.util.ServiceLoader;
import javax.imageio.spi.IIORegistry;

/**
 * {@code IIORegistry}, a class of module java.desktop, loads the services
 * that are the keys of its map; the analysis gives it the keys of every map.
 */
class ServiceUses {

    static void keys(Class<?> key) {
        Map<Class<?>, Object> map = new HashMap<>();
        map.put(key, "");
    }

    static class Literals {

        public static void main(String[] args) {
            keys(NoService.class);
            ServiceLoader.load(OwnService.class);
            IIORegistry.getDefaultInstance();
        }
    }

    static class Unknown {

        public static void main(String[] args) throws Exception {
            keys(Class.forName(args[0]));
            IIORegistry.getDefaultInstance();
        }
    }

    interface NoService {
    }

    interface OwnService {
    }
}
