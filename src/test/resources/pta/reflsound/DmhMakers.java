import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;

/**
 * Makes constructor method handles of a class that nothing else initializes
 * and of a class the analysis cannot name: with option
 * reflection-dmh-no-reflective the first class is initialized and the
 * second call is reported (the facts of the DirectMethodHandle path the
 * option cuts).
 */
public class DmhMakers {

    public static void main(String[] args) throws Throwable {
        known();
        unknown(args);
    }

    static void known() throws Throwable {
        MethodHandles.lookup().findConstructor(DmhMade.class, MethodType.methodType(void.class));
    }

    static void unknown(String[] args) throws Throwable {
        MethodHandles.lookup().findConstructor(Class.forName(args[0]), MethodType.methodType(void.class));
    }
}

class DmhMade {
    static {
        DmhMadeInit.hit();
    }
}

class DmhMadeInit {
    static void hit() {
    }
}
