public class ExceptionManyStarts {

    /**
     * Twelve places that start one class, whose start fails: each of them
     * throws the errors of that start, once the class exists and once its
     * {@code <clinit>} is seen to throw.
     */
    public static void main(String[] args) {
        try {
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
            Failing.value = 1;
        } catch (Error e) {
        }
    }

    static class Failing {

        static int value = fail();

        static int fail() {
            throw new Error();
        }
    }
}
