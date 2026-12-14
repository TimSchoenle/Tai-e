import java.lang.reflect.Method;
import java.util.concurrent.ForkJoinTask;

/**
 * A subclass of the public java. class ForkJoinTask makes its protected static
 * peekNextLocalTask accessible (checkCanSetAccessible lets it); then a
 * stranger may invoke it.
 */
public class EmrOpenOne extends ForkJoinTask<Void> {

    public static void main(String[] args) throws Exception {
        Method peek = ForkJoinTask.class.getDeclaredMethod("peekNextLocalTask");
        peek.setAccessible(true);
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
