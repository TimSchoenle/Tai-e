/**
 * A static helper that two static callers hand different objects.
 */
public class StaticHelper {

    static class A {
    }

    static class B {
    }

    public static void main(String[] args) {
        Object a = pass(new A());
        Object b = pass(new B());
        a.hashCode();
        b.hashCode();
    }

    static Object pass(Object given) {
        return given;
    }
}
