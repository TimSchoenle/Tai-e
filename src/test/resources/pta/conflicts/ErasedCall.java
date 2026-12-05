/**
 * An Object that reaches the narrower parameter of a method reference and of
 * a class through erased calls. No pair of pointers is offered two edges (the
 * call of the class goes to its bridge method): the program shows nothing
 * about the union of transfers.
 */
class ErasedCall {

    interface F<T> {
        Object f(T t);
    }

    static class Good {
    }

    static class Bad {
    }

    static class Impl implements F<Good> {
        public Object f(Good t) {
            return t;
        }
    }

    public static void main(String[] args) {
        Object[] values = {new Good(), new Bad()};
        Object value = values[args.length];
        Impl impl = new Impl();
        F reference = reference(impl);
        F either = args.length > 0 ? impl : reference;
        erased(either, value);
    }

    static F reference(Impl impl) {
        F<Good> reference = impl::f;
        return reference;
    }

    static Object erased(F f, Object value) {
        Object result = f.f(value);
        return result;
    }
}
