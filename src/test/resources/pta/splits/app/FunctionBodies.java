/**
 * Lambda bodies with a parameter of a functional interface, run at two call
 * sites of the application and at three of the library.
 */
class FunctionBodies {

    static class A {
    }

    static class B {
    }

    /** All that the body gets is captured. */
    static Runs.Fn all(Runs.Fn inner) {
        return () -> inner.get();
    }

    /** The body is handed a value beside the captured function. */
    static Runs.Pick some(Runs.Fn inner) {
        return value -> {
            inner.get();
            return value;
        };
    }

    /** The body is handed the function. */
    static Runs.Run none() {
        return function -> function.get();
    }

    public static void main(String[] args) {
        Runs.Fn allA = all(() -> new A());
        Runs.Fn allB = all(() -> new B());
        Runs.Fn both = args.length > 0 ? allA : allB;
        allA.get().hashCode();
        allB.get().hashCode();
        Runs.apply(both);
        Runs.again(both);
        Runs.last(both);

        Runs.Pick some = some(() -> new A());
        some.pick(new A()).toString();
        some.pick(new B()).toString();
        Runs.pick(some);

        Runs.Run none = none();
        none.run(() -> new A()).getClass();
        none.run(() -> new B()).getClass();
        Runs.run(none);
    }
}
