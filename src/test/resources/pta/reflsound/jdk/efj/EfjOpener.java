package jdk.efj;

import java.lang.reflect.Field;

/**
 * Stands for a class of the JDK (the check knows the JDK by package name)
 * that makes a Field object accessible.
 */
public class EfjOpener {

    public static void open(Field field) {
        field.setAccessible(true);
    }
}
