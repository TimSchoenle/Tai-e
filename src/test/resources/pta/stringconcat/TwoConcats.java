class TwoConcats {

    public static void main(String[] args) {
        String first = "a" + args[0] + args[1];
        String second = "b" + args[1] + args[0];
        System.out.println(first);
        System.out.println(second);
    }
}
