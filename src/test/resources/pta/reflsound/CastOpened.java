import sun.emrfix.CastOpener;

/**
 * CastHeld with a method of the JDK that opens the constructor: the calls that
 * wait for it run.
 */
class CastOpened {

    static Object sink;

    public static void main(String[] args) throws Exception {
        sink = CastHeld.openedElsewhere(args[0]);
        sink = CastOpener.openedByTheJdk(args[0]);
    }
}
