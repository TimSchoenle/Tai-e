package com.ibm.icu.impl;

/**
 * fx47 fixture: a class file that names URLHandler together with the text
 * handlers (as a reflective reader of the field would).
 */
public class Peek {

    public static Object peek() throws Exception {
        return URLHandler.class.getDeclaredField("handlers");
    }
}
