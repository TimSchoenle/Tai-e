import com.ibm.icu.impl.URLHandler;

import java.lang.reflect.Method;
import java.net.URL;
import java.util.HashMap;
import java.util.Map;

/**
 * fx47 fixture of option reflection-relay-urlhandler: another HashMap holds
 * Methods (merged with URLHandler.handlers by a context-insensitive HashMap):
 * Handler1.get(URL) (static, admitted), Victim.run(URL) and Victim.get(String)
 * (not admitted).
 */
public class UrlMain {

    public static void main(String[] args) throws Exception {
        Map<String, Method> other = new HashMap<>();
        other.put("a", Victim.class.getMethod("run", URL.class));
        other.put("b", Handler1.class.getDeclaredMethod("get", URL.class));
        other.put("c", Victim.class.getMethod("get", String.class));
        URLHandler.get(new URL("file:/x"));
    }
}

class Handler1 {
    static URLHandler get(URL url) {
        return null;
    }
}

class Victim {
    public static Object run(URL url) {
        return null;
    }

    public static Object get(String s) {
        return null;
    }
}
