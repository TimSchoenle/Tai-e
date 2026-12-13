import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Method;
import java.util.concurrent.ForkJoinTask;

/**
 * A subclass of the public java. class ForkJoinTask calls
 * setAccessible(AccessibleObject[], boolean): the protected static methods
 * of its public java. superclasses are opened, so a stranger may invoke
 * peekNextLocalTask.
 */
public class EmrOpenAll extends ForkJoinTask<Void> {

    public static void main(String[] args) throws Exception {
        Method peek = ForkJoinTask.class.getDeclaredMethod("peekNextLocalTask");
        AccessibleObject.setAccessible(new AccessibleObject[]{peek}, true);
        EmrStranger.call(peek);
    }

    @Override
    public Void getRawResult() {
        return null;
    }

    @Override
    protected void setRawResult(Void value) {
    }

    @Override
    protected boolean exec() {
        return true;
    }
}
