import java.util.function.Supplier;

/**
 * Enums that hand their {@code values} method, whose body clones an array, to
 * a maker: once as a method reference in the class start, once also called
 * directly.
 */
public class EnumMaker {

    enum Plain {
        A, B;

        static final Codec<Plain> CODEC = Codec.of(Plain::values);
    }

    enum Used {
        C, D;

        static final Codec<Used> CODEC = Codec.of(Used::values);
    }

    static final class Codec<E> {

        private final E[] all;

        private Codec(E[] all) {
            this.all = all;
        }

        static <E> Codec<E> of(Supplier<E[]> values) {
            return new Codec<>(values.get());
        }

        E get(int index) {
            return all[index];
        }
    }

    public static void main(String[] args) {
        usePlain(Plain.CODEC.get(0));
        useUsed(Used.CODEC.get(0));
        useDirect(Used.values()[1]);
    }

    static void usePlain(Object o) {
    }

    static void useUsed(Object o) {
    }

    static void useDirect(Object o) {
    }
}
