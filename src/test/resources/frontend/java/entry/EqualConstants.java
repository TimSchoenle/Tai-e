/** Both ways of a condition push the same constant: javac keeps the condition. */
class EqualConstants {

    public static void main(String[] args) {
        smallInt(args.length > 0);
        wideOne(args.length > 0);
        below(args.length > 0);
    }

    static int smallInt(boolean way) {
        return way ? 20 : 20;
    }

    static long wideOne(boolean way) {
        return way ? 1L : 1L;
    }

    /** The constant that lies under the condition is one value, pushed once. */
    static int below(boolean way) {
        return 30 - (way ? 20 : 20);
    }
}
