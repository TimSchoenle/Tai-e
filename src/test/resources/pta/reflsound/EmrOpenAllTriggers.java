import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.concurrent.TimeUnit;
import java.util.function.Supplier;

/**
 * Calls the private Collections.swap(Object[], int, int) and
 * Collections.rotate1(List, int) reflectively, without opening them; the
 * test plugin feeds a JDK opener site, which may open every member
 * without the options of s120 fx65. TimeUnit.$values() (private static
 * synthetic, no parameters) has the shape of option
 * reflection-openers-annotation-members; the other types give that shape its
 * members.
 */
public class EmrOpenAllTriggers {

    public static void main(String[] args) throws Exception {
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
        Method rotate1 = Collections.class.getDeclaredMethod("rotate1", List.class, int.class);
        rotate1.invoke(null, new Object[]{new ArrayList<Object>(), 1});
        Supplier<Object> noCapture = () -> "x";
        noCapture.get();
        TimeUnit.class.getDeclaredMethod("$values").invoke(null);
    }
}

@Retention(RetentionPolicy.RUNTIME)
@interface EmrAnno {
    int value();

    String[] names();
}

interface EmrShapes {
    String withParam(int i);

    String withThrows() throws Exception;

    void returnsVoid();

    int[][] returnsMatrix();

    default String byDefault() {
        return "";
    }
}

abstract class EmrAbstract {
    public abstract int element();
}
