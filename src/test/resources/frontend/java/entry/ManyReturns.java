/**
 * A method with a return variable of its own per return.
 */
public class ManyReturns {

    public static void main(String[] args) {
        pick(args.length, args, args, args, args, args, args, args, args);
    }

    static Object pick(int kind, Object a, Object b, Object c, Object d,
                       Object e, Object f, Object g, Object h) {
        switch (kind) {
            case 0:
                return a;
            case 1:
                return b;
            case 2:
                return c;
            case 3:
                return d;
            case 4:
                return e;
            case 5:
                return f;
            case 6:
                return g;
            default:
                return h;
        }
    }
}
