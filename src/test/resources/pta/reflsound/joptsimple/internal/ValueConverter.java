package joptsimple.internal;

/**
 * Stand-in of jopt-simple's joptsimple.ValueConverter.
 */
public interface ValueConverter {

    Object convert(String value);
}
