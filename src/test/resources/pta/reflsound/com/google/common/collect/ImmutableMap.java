package com.google.common.collect;

/**
 * Stand-in of Guava's class of this name: it keeps its values in an array
 * that one allocation site makes, so that the analysis merges the values of
 * all its maps, as it does for the real class.
 */
public class ImmutableMap<K, V> {

    private final Object[] values;

    private ImmutableMap(Object[] values) {
        this.values = values;
    }

    public static <K, V> Builder<K, V> builder() {
        return new Builder<>();
    }

    @SuppressWarnings("unchecked")
    public V get(Object key) {
        return (V) values[0];
    }

    public static class Builder<K, V> {

        private final Object[] values = new Object[1];

        public Builder<K, V> put(K key, V value) {
            values[0] = value;
            return this;
        }

        public ImmutableMap<K, V> buildKeepingLast() {
            return new ImmutableMap<>(values);
        }
    }
}
