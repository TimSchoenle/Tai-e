/** Functions that go through methods of the library before they run. */
class Handed {

    static class A {
    }

    static class B {
    }

    static class Host implements Forwards.Host {
        @Override
        public Object run(Runs.Fn fn) {
            return fn.get();
        }
    }

    public static void main(String[] args) {
        Host host = new Host();
        Forwards.first(() -> new A()).hashCode();
        Forwards.first(() -> new B()).hashCode();
        Forwards.through(host, () -> new A()).hashCode();
        Forwards.through(host, () -> new B()).hashCode();
        Callbacks.run(() -> new A()).hashCode();
        Callbacks.run(() -> new B()).hashCode();
        Forwards.keep(() -> new A()).hashCode();
        Forwards.keep(() -> new B()).hashCode();
        Forwards.wrap(() -> new A()).hashCode();
        Forwards.wrap(() -> new B()).hashCode();
        Forwards.again();
    }
}
