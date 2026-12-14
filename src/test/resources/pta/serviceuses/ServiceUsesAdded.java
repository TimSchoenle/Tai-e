import com.sun.tools.javac.file.JavacFileManager;

/**
 * A class of module jdk.compiler adds the use of a service to its module and
 * loads the service.
 */
class ServiceUsesAdded {

    interface AddedService {
    }

    public static void main(String[] args) throws Exception {
        new JavacFileManager(null, false, null).getServiceLoader(null, AddedService.class);
    }
}
