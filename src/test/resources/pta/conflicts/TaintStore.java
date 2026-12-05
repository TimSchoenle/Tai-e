/**
 * A variable that a taint transfer passes into a field and that the program
 * stores into the same field: the transfer passes only taints and its edge
 * is of the kind OTHER; a store edge added after it is refused.
 */
class TaintStore {

    static class Box {
        Object f;
    }

    public static void main(String[] args) {
        Object s = new Object();
        Box p = new Box();
        // the transfer's edge s -> p.f comes first: q gets the box later
        mark(s, p);
        Box q = id(p);
        q.f = s;
        Object late = p.f;

        // both bases get the box through calls: the order decides
        Object t = new Object();
        Box o = new Box();
        Box x = one(o);
        Box y = two(o);
        mark(t, x);
        y.f = t;
        Object either = o.f;
    }

    static void mark(Object value, Box box) {
    }

    static Box id(Box b) {
        return b;
    }

    static Box one(Box b) {
        return b;
    }

    static Box two(Box b) {
        return b;
    }
}
