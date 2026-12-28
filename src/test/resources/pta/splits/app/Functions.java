class Functions {

    interface Fn {
        Object get();
    }

    interface Codec {
        Object decode();

        String name();
    }

    static class A {
    }

    static class B {
    }

    static Object apply(Fn fn) {
        return fn.get();
    }

    /** Hands the function on to a helper of its own. */
    static Object twice(Fn fn) {
        apply(fn);
        return apply(fn);
    }

    /** Holds its argument in an object of an anonymous class. */
    static Codec codec(Object value, String name) {
        return new Codec() {
            @Override
            public Object decode() {
                return value;
            }

            @Override
            public String name() {
                return name;
            }
        };
    }

    public static void main(String[] args) {
        apply(() -> new A()).hashCode();
        apply(() -> new B()).hashCode();
        twice(() -> new A()).hashCode();
        twice(() -> new B()).hashCode();
        Codec a = codec(new A(), "a");
        Codec b = codec(new B(), "b");
        (args.length > 0 ? a : b).decode();
        a.decode().hashCode();
        b.decode().hashCode();
        Runs.apply(() -> new A()).hashCode();
        Runs.apply(() -> new B()).hashCode();
    }
}
