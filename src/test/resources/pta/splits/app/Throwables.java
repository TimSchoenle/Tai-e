class Throwables {

    static class CauseA extends RuntimeException {
    }

    static class CauseB extends RuntimeException {
    }

    static class WrapsA extends RuntimeException {
        WrapsA(Throwable cause) {
            super(cause);
        }
    }

    static class WrapsB extends RuntimeException {
        WrapsB(Throwable cause) {
            super(cause);
        }
    }

    public static void main(String[] args) {
        Throwable a = new WrapsA(new CauseA()).getCause();
        Throwable b = new WrapsB(new CauseB()).getCause();
        a.printStackTrace();
        b.printStackTrace();
    }
}
