import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;

/**
 * Two containers of each kind, each filled with objects of its own class;
 * each sink takes what is read back from one of them.
 */
public class ContainerOwners {

    public static void main(String[] args) {
        lists();
        sets();
        maps();
        subclasses();
        linkedLists();
        functions();
        made();
        nested(3);
    }

    static void lists() {
        List<Object> l1 = new ArrayList<>();
        List<Object> l2 = new ArrayList<>();
        l1.add(new One());
        l2.add(new Two());
        sinkList1(l1.get(0));
        sinkList2(l2.get(0));
        // an empty list grows from the empty array that all lists share
        List<Object> g1 = new ArrayList<>(0);
        List<Object> g2 = new ArrayList<>(0);
        g1.addAll(l1);
        g2.addAll(l2);
        sinkGrown1(g1.iterator().next());
        sinkGrown2(g2.iterator().next());
        sinkArray1(l1.toArray()[0]);
        sinkArray2(l2.toArray()[0]);
    }

    static void sets() {
        // HashSet keeps its elements in a map of its own; addAll is
        // inherited from AbstractCollection
        List<Object> l1 = new ArrayList<>();
        List<Object> l2 = new ArrayList<>();
        l1.add(new One());
        l2.add(new Two());
        Set<Object> s1 = new HashSet<>();
        Set<Object> s2 = new HashSet<>();
        s1.addAll(l1);
        s2.addAll(l2);
        sinkSet1(s1.iterator().next());
        sinkSet2(s2.iterator().next());
    }

    static void maps() {
        Map<Object, Object> m1 = new HashMap<>();
        Map<Object, Object> m2 = new LinkedHashMap<>();
        m1.put(new One(), new One());
        m2.put(new Two(), new Two());
        sinkMap1(m1.get("k"));
        sinkMap2(m2.get("k"));
        for (Map.Entry<Object, Object> entry : m1.entrySet()) {
            sinkKey1(entry.getKey());
        }
        for (Map.Entry<Object, Object> entry : m2.entrySet()) {
            sinkKey2(entry.getKey());
        }
    }

    static void subclasses() {
        Map<Object, Object> m1 = new OwnMap();
        Map<Object, Object> m2 = new OwnMap();
        m1.put("k", new One());
        m2.put("k", new Two());
        sinkOwn1(m1.get("k"));
        sinkOwn2(m2.get("k"));
    }

    static void linkedLists() {
        List<Object> l1 = new LinkedList<>();
        List<Object> l2 = new LinkedList<>();
        l1.add(new One());
        l2.add(new Two());
        sinkLinked1(l1.get(0));
        sinkLinked2(l2.get(0));
    }

    /**
     * A lambda body that makes a list, run by a list's own method, under
     * lambdas that do the same: contexts must not grow with the nesting.
     */
    static void nested(int depth) {
        java.util.function.Supplier<List<Object>> maker = () -> new ArrayList<>();
        List<Object> list = maker.get();
        list.add(new One());
        list.forEach(element -> {
            if (depth > 0) {
                nested(depth - 1);
            }
        });
    }

    /**
     * Containers from helpers that return what they allocate.
     */
    static void made() {
        List<Object> l1 = Makers.newList();
        List<Object> l2 = Makers.newList();
        l1.add(new One());
        l2.add(new Two());
        sinkMade1(l1.get(0));
        sinkMade2(l2.get(0));
        sinkCopied1(Makers.copy(l1).get(0));
        sinkCopied2(Makers.copy(l2).get(0));
        Set<Object> s1 = Makers.newSet();
        Set<Object> s2 = Makers.newSet();
        s1.add(new One());
        s2.add(new Two());
        sinkMadeSet1(s1.iterator().next());
        sinkMadeSet2(s2.iterator().next());
        List<Object> p1 = Makers.passed();
        List<Object> p2 = Makers.passed();
        p1.add(new One());
        p2.add(new Two());
        sinkPassed1(p1.get(0));
        sinkPassed2(p2.get(0));
        List<Object> b1 = Library.newList();
        List<Object> b2 = Library.newList();
        b1.add(new One());
        b2.add(new Two());
        sinkLibrary1(b1.get(0));
        sinkLibrary2(b2.get(0));
        sinkInside1(Library.first(new One()));
        sinkInside2(Library.second(new Two()));
        List<Object> h1 = new Library().handed;
        List<Object> h2 = new Library().handed;
        h1.add(new One());
        h2.add(new Two());
        sinkHanded1(h1.get(0));
        sinkHanded2(h2.iterator().next());
        // into a container of the application and out of it again
        List<Object> own1 = new ArrayList<>(h1);
        sinkTaken1(own1.get(0));
        sinkTaken2(new ArrayList<>(b2).get(0));
    }

    static void sinkHanded1(Object o) {
    }

    static void sinkHanded2(Object o) {
    }

    static void sinkTaken1(Object o) {
    }

    static void sinkTaken2(Object o) {
    }

    static void sinkLibrary1(Object o) {
    }

    static void sinkLibrary2(Object o) {
    }

    static void sinkInside1(Object o) {
    }

    static void sinkInside2(Object o) {
    }

    static void sinkMade1(Object o) {
    }

    static void sinkMade2(Object o) {
    }

    static void sinkCopied1(Object o) {
    }

    static void sinkCopied2(Object o) {
    }

    static void sinkMadeSet1(Object o) {
    }

    static void sinkMadeSet2(Object o) {
    }

    static void sinkPassed1(Object o) {
    }

    static void sinkPassed2(Object o) {
    }

    /**
     * Two functions handed to one list.
     */
    static void functions() {
        List<Object> list = new ArrayList<>();
        list.add(new One());
        first(list);
        second(list);
    }

    static void first(List<Object> list) {
        list.forEach(new First());
    }

    static void second(List<Object> list) {
        list.forEach(new Second());
    }

    static void sinkList1(Object o) {
    }

    static void sinkList2(Object o) {
    }

    static void sinkGrown1(Object o) {
    }

    static void sinkGrown2(Object o) {
    }

    static void sinkArray1(Object o) {
    }

    static void sinkArray2(Object o) {
    }

    static void sinkSet1(Object o) {
    }

    static void sinkSet2(Object o) {
    }

    static void sinkMap1(Object o) {
    }

    static void sinkMap2(Object o) {
    }

    static void sinkKey1(Object o) {
    }

    static void sinkKey2(Object o) {
    }

    static void sinkOwn1(Object o) {
    }

    static void sinkOwn2(Object o) {
    }

    static void sinkLinked1(Object o) {
    }

    static void sinkLinked2(Object o) {
    }
}

class One {
}

class Two {
}

class Makers {
    static List<Object> newList() {
        return new ArrayList<>();
    }

    static Set<Object> newSet() {
        HashSet<Object> set = new HashSet<>();
        return set;
    }

    /**
     * Returns what another helper made.
     */
    static List<Object> passed() {
        return newList();
    }

    /**
     * Returns its own allocation on one way, another helper's on the other.
     */
    static List<Object> copy(Iterable<Object> from) {
        return from instanceof List ? new ArrayList<>((List<Object>) from) : fill(from);
    }

    static List<Object> fill(Iterable<Object> from) {
        List<Object> list = new ArrayList<>();
        for (Object one : from) {
            list.add(one);
        }
        return list;
    }
}

class OwnMap extends HashMap<Object, Object> {
}

class First implements Consumer<Object> {
    public void accept(Object o) {
    }
}

class Second implements Consumer<Object> {
    public void accept(Object o) {
    }
}
