package com.sun.jna;

import java.util.List;

/**
 * Stand-in of JNA 5.17.0's interface of this name.
 */
public interface Callback {

    List<String> FORBIDDEN_NAMES = List.of("hashCode", "equals", "toString");
}
