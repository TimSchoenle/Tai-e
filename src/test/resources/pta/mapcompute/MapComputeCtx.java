import java.lang.reflect.Method;
import java.util.Collections;
import java.util.HashMap;
import java.util.Map;
import java.util.Properties;
import java.util.TreeMap;
import java.util.concurrent.ConcurrentHashMap;
import java.util.function.Function;

/**
 * Fixture of option map-compute-site-contexts: two computeIfAbsent calls per
 * map kind, each with its own key class and its own function; each function
 * hands the key it gets to its own sink. Also a function that is passed to
 * two calls and called directly, a function class (no lambda), and a
 * reflective call of computeIfAbsent.
 */
public class MapComputeCtx {

    public static void main(String[] args) throws Exception {
        ConcurrentHashMap<Object, Object> chm = new ConcurrentHashMap<>();
        chm.computeIfAbsent(new ChmKey1(), k -> { sinkChm1(k); return k; });
        chm.computeIfAbsent(new ChmKey2(), k -> { sinkChm2(k); return k; });

        HashMap<Object, Object> hash = new HashMap<>();
        hash.computeIfAbsent(new HashKey1(), k -> { sinkHash1(k); return k; });
        hash.computeIfAbsent(new HashKey2(), k -> { sinkHash2(k); return k; });

        TreeMap<Object, Object> tree = new TreeMap<>();
        tree.computeIfAbsent(new TreeKey1(), k -> { sinkTree1(k); return k; });
        tree.computeIfAbsent(new TreeKey2(), k -> { sinkTree2(k); return k; });

        Properties props = new Properties();
        props.computeIfAbsent(new PropKey1(), k -> { sinkProp1(k); return k; });
        props.computeIfAbsent(new PropKey2(), k -> { sinkProp2(k); return k; });

        Map<Object, Object> sync = Collections.synchronizedMap(new HashMap<>());
        sync.computeIfAbsent(new SyncKey1(), k -> { sinkSync1(k); return k; });
        sync.computeIfAbsent(new SyncKey2(), k -> { sinkSync2(k); return k; });

        chm.computeIfAbsent(new FnKey1(), new Fn1());
        chm.computeIfAbsent(new FnKey2(), new Fn2());

        Function<Object, Object> shared = k -> { sinkShared(k); return k; };
        chm.computeIfAbsent(new SharedKey1(), shared);
        hash.computeIfAbsent(new SharedKey2(), shared);
        shared.apply(new SharedDirect());

        Method compute = ConcurrentHashMap.class.getMethod("computeIfAbsent", Object.class, Function.class);
        Function<Object, Object> reflective = k -> { sinkRefl(k); return k; };
        compute.invoke(chm, new ReflKey(), reflective);
    }

    static void sinkChm1(Object o) {
    }

    static void sinkChm2(Object o) {
    }

    static void sinkHash1(Object o) {
    }

    static void sinkHash2(Object o) {
    }

    static void sinkTree1(Object o) {
    }

    static void sinkTree2(Object o) {
    }

    static void sinkProp1(Object o) {
    }

    static void sinkProp2(Object o) {
    }

    static void sinkSync1(Object o) {
    }

    static void sinkSync2(Object o) {
    }

    static void sinkFn1(Object o) {
    }

    static void sinkFn2(Object o) {
    }

    static void sinkShared(Object o) {
    }

    static void sinkRefl(Object o) {
    }
}

class Fn1 implements Function<Object, Object> {
    public Object apply(Object k) {
        MapComputeCtx.sinkFn1(k);
        return k;
    }
}

class Fn2 implements Function<Object, Object> {
    public Object apply(Object k) {
        MapComputeCtx.sinkFn2(k);
        return k;
    }
}

class ChmKey1 {
}

class ChmKey2 {
}

class HashKey1 {
}

class HashKey2 {
}

class TreeKey1 {
}

class TreeKey2 {
}

class PropKey1 {
}

class PropKey2 {
}

class SyncKey1 {
}

class SyncKey2 {
}

class FnKey1 {
}

class FnKey2 {
}

class SharedKey1 {
}

class SharedKey2 {
}

class SharedDirect {
}

class ReflKey {
}
