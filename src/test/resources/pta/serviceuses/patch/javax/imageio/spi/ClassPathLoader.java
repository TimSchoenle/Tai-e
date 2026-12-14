package javax.imageio.spi;

import java.util.ServiceLoader;

/**
 * Compiled as a class of java.desktop, read from the class path.
 */
public class ClassPathLoader {

    interface PatchService {
    }

    public static void main(String[] args) {
        ServiceLoader.load(PatchService.class);
    }
}
