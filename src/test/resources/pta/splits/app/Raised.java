/** Throwables that reflective calls make, beside one of an allocation. */
class Raised {

    static class CauseA extends RuntimeException {
    }

    static class CauseB extends RuntimeException {
    }

    static class CauseC extends RuntimeException {
    }

    static class MadeA extends RuntimeException {
    }

    static class MadeB extends RuntimeException {
    }

    static class Own extends RuntimeException {
    }

    public static void main(String[] args) throws Exception {
        Throwable a = (Throwable) Class.forName("Raised$MadeA").newInstance();
        Throwable b = (Throwable) Class.forName("Raised$MadeB").newInstance();
        Throwable own = new Own();
        a.initCause(new CauseA());
        b.initCause(new CauseB());
        own.initCause(new CauseC());
        Throwable ofA = a.getCause();
        Throwable ofB = b.getCause();
        Throwable ofOwn = own.getCause();
        ofA.printStackTrace();
        ofB.printStackTrace();
        ofOwn.printStackTrace();
    }
}
