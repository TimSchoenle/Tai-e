import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;

/**
 * Objects that can be cloned (by their own interface, by the one of a
 * superclass, by an interface below Cloneable) and one that cannot, at one
 * call of Object.clone(); a second call that only gets what can be cloned; an
 * array; and a call by reflection.
 */
public class CloneChecked {

    static class Base {

        Object copy() {
            try {
                return super.clone();
            } catch (CloneNotSupportedException e) {
                caughtShared(e);
                return null;
            }
        }
    }

    static class Plain extends Base {
    }

    static class Direct extends Base implements Cloneable {
    }

    static class BelowDirect extends Direct {
    }

    interface Marked extends Cloneable {
    }

    static class ByInterface extends Base implements Marked {
    }

    static class BelowInterface extends ByInterface {
    }

    static class Good implements Cloneable {

        Object copy() {
            try {
                return super.clone();
            } catch (CloneNotSupportedException e) {
                caughtGood(e);
                return null;
            }
        }
    }

    public static void main(String[] args) throws Exception {
        Base[] all = {new Plain(), new Direct(), new BelowDirect(), new ByInterface(), new BelowInterface()};
        for (Base one : all) {
            shared(one.copy());
        }
        good(new Good().copy());
        Object[] array = {new Good()};
        array(array.clone());
        Method clone = Object.class.getDeclaredMethod("clone");
        try {
            reflected(clone.invoke(args.length == 0 ? new Plain() : new Direct()));
        } catch (InvocationTargetException e) {
            caughtReflected(e.getTargetException());
        }
    }

    static void shared(Object o) {
    }

    static void good(Object o) {
    }

    static void array(Object o) {
    }

    static void reflected(Object o) {
    }

    static void caughtShared(Object o) {
    }

    static void caughtGood(Object o) {
    }

    static void caughtReflected(Object o) {
    }
}
