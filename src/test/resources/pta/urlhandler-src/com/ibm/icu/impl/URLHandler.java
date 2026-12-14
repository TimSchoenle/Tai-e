package com.ibm.icu.impl;

import java.io.BufferedReader;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.lang.reflect.Method;
import java.net.URL;
import java.util.HashMap;
import java.util.Map;

/**
 * fx47 fixture: the shape of icu4j 78.3 URLHandler (handlers filled in
 * clinit from urlhandler.props with getDeclaredMethod("get", {URL.class}),
 * read in get(URL) for one Method.invoke with a null receiver).
 */
public abstract class URLHandler {

    private static final Map<String, Method> handlers;

    static {
        Map<String, Method> h = null;
        try {
            InputStream is = URLHandler.class.getClassLoader().getResourceAsStream("urlhandler.props");
            if (is != null) {
                Class<?>[] params = {URL.class};
                BufferedReader br = new BufferedReader(new InputStreamReader(is));
                for (String line = br.readLine(); line != null; line = br.readLine()) {
                    int ix = line.indexOf('=');
                    String key = line.substring(0, ix).trim();
                    String value = line.substring(ix + 1).trim();
                    Class<?> cl = Class.forName(value);
                    Method m = cl.getDeclaredMethod("get", params);
                    if (h == null) {
                        h = new HashMap<String, Method>();
                    }
                    h.put(key, m);
                }
                br.close();
            }
        } catch (Throwable t) {
            // as icu: ignored
        }
        handlers = h;
    }

    public static URLHandler get(URL url) {
        if (url == null) {
            return null;
        }
        String protocol = url.getProtocol();
        if (handlers != null) {
            Method m = handlers.get(protocol);
            if (m != null) {
                try {
                    URLHandler handler = (URLHandler) m.invoke(null, new Object[]{url});
                    if (handler != null) {
                        return handler;
                    }
                } catch (Exception e) {
                    // as icu: ignored
                }
            }
        }
        return null;
    }
}
