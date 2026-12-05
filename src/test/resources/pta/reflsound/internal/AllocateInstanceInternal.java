import jdk.internal.misc.Unsafe;

/**
 * jdk.internal.misc.Unsafe.allocateInstance gives an object of the class,
 * whose methods are called on it (T2). Compiled with
 * --add-exports java.base/jdk.internal.misc=ALL-UNNAMED.
 */
public class AllocateInstanceInternal {

    public static void main(String[] args) throws Exception {
        made().m();
    }

    static AiiFoo made() throws Exception {
        return (AiiFoo) Unsafe.getUnsafe().allocateInstance(AiiFoo.class);
    }
}

class AiiFoo {
    void m() {
    }
}
