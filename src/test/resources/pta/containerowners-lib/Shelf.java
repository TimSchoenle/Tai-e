package store;

import java.util.AbstractList;
import java.util.Collection;

/**
 * A list of a library outside the JDK: made by static methods, with a
 * builder, filled only when it is made.
 */
public final class Shelf extends AbstractList<Object> {

    private final Object[] items;

    private Shelf(Object[] items) {
        this.items = items;
    }

    public static Shelf of(Object first, Object second) {
        return make(first, second);
    }

    private static Shelf make(Object... items) {
        return new Shelf(Checks.present(items));
    }

    public static Shelf copyOf(Collection<Object> from) {
        Builder builder = new Builder();
        for (Object one : from) {
            builder.add(one);
        }
        return builder.build();
    }

    public static Builder builder() {
        return new Builder();
    }

    @Override
    public Object get(int index) {
        return items[index];
    }

    @Override
    public int size() {
        return items.length;
    }

    public static final class Builder {

        private final Object[] items = new Object[4];

        private int size;

        public Builder add(Object one) {
            items[size++] = one;
            return this;
        }

        public Shelf build() {
            return make(items);
        }
    }
}

/**
 * No container itself: hands the contents on.
 */
final class Checks {

    static Object[] present(Object[] items) {
        Object[] copy = new Object[items.length];
        for (int i = 0; i < items.length; i++) {
            copy[i] = items[i];
        }
        return copy;
    }
}
