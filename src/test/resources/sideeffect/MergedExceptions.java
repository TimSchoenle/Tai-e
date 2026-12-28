class MergedExceptions {

    public static void main(String[] args) {
        Coded first = new Coded();
        first.code = 1;
        Coded second = new Coded();
        second.code = 2;
        Integer.parseInt("none");
    }

    static class Coded extends RuntimeException {
        int code;
    }
}
