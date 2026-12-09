import java.util.ArrayList;
import java.util.HashMap;
import java.util.Iterator;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;

/**
 * Two containers of each kind, each filled by its own user with objects of
 * its own class; each sink takes what one user reads back.
 */
public class ContainerCtx {

    public static void main(String[] args) {
        hashMaps();
        arrayLists();
        linkedLists();
        treeMaps();
        subclassMap();
    }

    static void hashMaps() {
        Map<String, Object> m1 = new HashMap<>();
        Map<String, Object> m2 = new HashMap<>();
        m1.put("k", new MapA());
        m2.put("k", new MapB());
        sinkMapGet1(m1.get("k"));
        sinkMapGet2(m2.get("k"));
        for (Map.Entry<String, Object> e : m1.entrySet()) {
            sinkMapEntry1(e.getValue());
        }
        for (Map.Entry<String, Object> e : m2.entrySet()) {
            sinkMapEntry2(e.getValue());
        }
        sinkMapValues1(m1.values().iterator().next());
        sinkMapValues2(m2.values().iterator().next());
        // one call site with the receivers of both maps
        getK(m1);
        getK(m2);
    }

    static Object getK(Map<String, Object> m) {
        return m.get("k");
    }

    static void arrayLists() {
        List<Object> l1 = new ArrayList<>();
        List<Object> l2 = new ArrayList<>();
        l1.add(new ListC());
        l2.add(new ListD());
        sinkListGet1(l1.get(0));
        sinkListGet2(l2.get(0));
        Iterator<Object> i1 = l1.iterator();
        Iterator<Object> i2 = l2.iterator();
        sinkListIter1(i1.next());
        sinkListIter2(i2.next());
    }

    static void linkedLists() {
        LinkedList<Object> q1 = new LinkedList<>();
        LinkedList<Object> q2 = new LinkedList<>();
        q1.add(new LinkE());
        q2.add(new LinkF());
        sinkLinkFirst1(q1.getFirst());
        sinkLinkFirst2(q2.getFirst());
        // ArrayList(Collection) copies through the static Arrays.copyOf(U[], int, Class)
        List<Object> c1 = new ArrayList<>(q1);
        List<Object> c2 = new ArrayList<>(q2);
        sinkCopy1(c1.get(0));
        sinkCopy2(c2.get(0));
    }

    static void treeMaps() {
        TreeMap<String, Object> t1 = new TreeMap<>();
        TreeMap<String, Object> t2 = new TreeMap<>();
        t1.put("k", new TreeG());
        t2.put("k", new TreeH());
        sinkTreeGet1(t1.get("k"));
        sinkTreeGet2(t2.get("k"));
    }

    static void subclassMap() {
        MyMap own = new MyMap();
        own.put("k", new OwnI());
        sinkOwnGet(own.get("k"));
    }

    static void sinkMapGet1(Object o) {
    }

    static void sinkMapGet2(Object o) {
    }

    static void sinkMapEntry1(Object o) {
    }

    static void sinkMapEntry2(Object o) {
    }

    static void sinkMapValues1(Object o) {
    }

    static void sinkMapValues2(Object o) {
    }

    static void sinkListGet1(Object o) {
    }

    static void sinkListGet2(Object o) {
    }

    static void sinkListIter1(Object o) {
    }

    static void sinkListIter2(Object o) {
    }

    static void sinkLinkFirst1(Object o) {
    }

    static void sinkLinkFirst2(Object o) {
    }

    static void sinkCopy1(Object o) {
    }

    static void sinkCopy2(Object o) {
    }

    static void sinkTreeGet1(Object o) {
    }

    static void sinkTreeGet2(Object o) {
    }

    static void sinkOwnGet(Object o) {
    }
}

class MapA {
}

class MapB {
}

class ListC {
}

class ListD {
}

class LinkE {
}

class LinkF {
}

class TreeG {
}

class TreeH {
}

class OwnI {
}

class MyMap extends HashMap<String, Object> {
}
