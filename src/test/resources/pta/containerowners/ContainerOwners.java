import store.Shelf;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.Consumer;
import java.util.function.Supplier;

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
        holders();
        nested(new One());
        listed();
        notListed();
        factories();
        factoriesBeside();
        optionals(args.length == 0);
        optionalsBeside();
        immutables();
        immutablesBeside();
    }

    /**
     * The test lists the calls of {@code of} and {@code copyOf}.
     */
    static void immutables() {
        List<Object> l1 = new ArrayList<>();
        List<Object> l2 = new ArrayList<>();
        l1.add(new One());
        l2.add(new Two());
        List<Object> c1 = List.copyOf(l1);
        List<Object> c2 = List.copyOf(l2);
        sinkListCopy1(c1.get(0));
        sinkListCopy2(c2.get(0));
        // an immutable list is handed back as it is
        sinkCopyOfCopy1(List.copyOf(c1).iterator().next());
        sinkCopyOfCopy2(List.copyOf(c2).iterator().next());
        sinkThree1(List.<Object>of(new One(), new One(), new One()).get(0));
        sinkThree2(List.<Object>of(new Two(), new Two(), new Two()).get(0));
        sinkOfArray1(List.of(l1.toArray()).get(0));
        sinkOfArray2(List.of(l2.toArray()).get(0));
        sinkSetCopy1(Set.copyOf(l1).iterator().next());
        sinkSetCopy2(Set.copyOf(l2).iterator().next());
        Map<Object, Object> m1 = new HashMap<>();
        Map<Object, Object> m2 = new HashMap<>();
        m1.put("k", new One());
        m2.put("k", new Two());
        sinkMapCopy1(Map.copyOf(m1).get("k"));
        sinkMapCopy2(Map.copyOf(m2).get("k"));
    }

    static void immutablesBeside() {
        List<Object> l1 = new ArrayList<>();
        List<Object> l2 = new ArrayList<>();
        l1.add(new One());
        l2.add(new Two());
        sinkListCopyBeside1(List.copyOf(l1).get(0));
        sinkListCopyBeside2(List.copyOf(l2).get(0));
    }

    static void sinkListCopy1(Object o) {
    }

    static void sinkListCopy2(Object o) {
    }

    static void sinkCopyOfCopy1(Object o) {
    }

    static void sinkCopyOfCopy2(Object o) {
    }

    static void sinkThree1(Object o) {
    }

    static void sinkThree2(Object o) {
    }

    static void sinkOfArray1(Object o) {
    }

    static void sinkOfArray2(Object o) {
    }

    static void sinkSetCopy1(Object o) {
    }

    static void sinkSetCopy2(Object o) {
    }

    static void sinkMapCopy1(Object o) {
    }

    static void sinkMapCopy2(Object o) {
    }

    static void sinkListCopyBeside1(Object o) {
    }

    static void sinkListCopyBeside2(Object o) {
    }

    /**
     * The test lists the calls that make these, and the empty one all share.
     */
    static void optionals(boolean empty) {
        sinkWrapped1(Optional.of((Object) new One()).get());
        sinkWrapped2(Optional.of((Object) new Two()).get());
        Optional<Object> maybe1 = Optional.empty();
        Optional<Object> maybe2 = Optional.empty();
        if (!empty) {
            maybe1 = Optional.ofNullable(new One());
            maybe2 = Optional.ofNullable(new Two());
        }
        sinkMaybe1(maybe1.orElse(null));
        sinkMaybe2(maybe2.orElse(null));
        Optional<String> some = Optional.of("");
        sinkMapped1(some.map(text -> (Object) new One()).get());
        sinkMapped2(some.map(text -> (Object) new Two()).get());
    }

    static void optionalsBeside() {
        sinkWrappedBeside1(Optional.of((Object) new One()).get());
        sinkWrappedBeside2(Optional.of((Object) new Two()).get());
    }

    static void sinkWrapped1(Object o) {
    }

    static void sinkWrapped2(Object o) {
    }

    static void sinkMaybe1(Object o) {
    }

    static void sinkMaybe2(Object o) {
    }

    static void sinkMapped1(Object o) {
    }

    static void sinkMapped2(Object o) {
    }

    static void sinkWrappedBeside1(Object o) {
    }

    static void sinkWrappedBeside2(Object o) {
    }

    /**
     * Containers from static methods of container classes; the test lists the
     * first call of each kind here.
     */
    static void factories() {
        sinkShelf1(Shelf.of(new One(), new One()).get(0));
        sinkShelf2(Shelf.of(new Two(), new Two()).get(0));
        sinkBuilt1(Shelf.builder().add(new One()).build().iterator().next());
        sinkBuilt2(Shelf.builder().add(new Two()).build().iterator().next());
        List<Object> l1 = new ArrayList<>();
        List<Object> l2 = new ArrayList<>();
        l1.add(new One());
        l2.add(new Two());
        sinkCopyOf1(Shelf.copyOf(l1).get(0));
        sinkCopyOf2(Shelf.copyOf(l2).get(0));
        sinkSingle1(Collections.singletonList((Object) new One()).get(0));
        sinkSingle2(Collections.singletonList((Object) new Two()).get(0));
    }

    /**
     * The same calls in another method.
     */
    static void factoriesBeside() {
        sinkShelfBeside1(Shelf.of(new One(), new One()).get(0));
        sinkShelfBeside2(Shelf.of(new Two(), new Two()).get(0));
        sinkSingleBeside1(Collections.singletonList((Object) new One()).get(0));
        sinkSingleBeside2(Collections.singletonList((Object) new Two()).get(0));
    }

    static void sinkShelf1(Object o) {
    }

    static void sinkShelf2(Object o) {
    }

    static void sinkBuilt1(Object o) {
    }

    static void sinkBuilt2(Object o) {
    }

    static void sinkCopyOf1(Object o) {
    }

    static void sinkCopyOf2(Object o) {
    }

    static void sinkSingle1(Object o) {
    }

    static void sinkSingle2(Object o) {
    }

    static void sinkShelfBeside1(Object o) {
    }

    static void sinkShelfBeside2(Object o) {
    }

    static void sinkSingleBeside1(Object o) {
    }

    static void sinkSingleBeside2(Object o) {
    }

    /**
     * The first two lists of a library's maker, two lists of its own and the
     * first two of constructor references are on the list of the test.
     */
    static void listed() {
        List<Object> w1 = Library.newList();
        List<Object> w2 = Library.newList();
        List<Object> n1 = Library.newList();
        List<Object> n2 = Library.newList();
        w1.add(new One());
        w2.add(new Two());
        n1.add(new One());
        n2.add(new Two());
        sinkListed1(w1.get(0));
        sinkListed2(w2.get(0));
        sinkBeside1(n1.get(0));
        sinkBeside2(n2.get(0));
        List<Object> d1 = new ArrayList<>();
        List<Object> d2 = new ArrayList<>();
        d1.add(new One());
        d2.add(new Two());
        sinkListedOwn1(d1.get(0));
        sinkListedOwn2(d2.get(0));
        Supplier<List<Object>> m1 = ArrayList::new;
        Supplier<List<Object>> m2 = ArrayList::new;
        Supplier<List<Object>> m3 = ArrayList::new;
        Supplier<List<Object>> m4 = ArrayList::new;
        List<Object> r1 = m1.get();
        List<Object> r2 = m2.get();
        List<Object> r3 = m3.get();
        List<Object> r4 = m4.get();
        r1.add(new One());
        r2.add(new Two());
        r3.add(new One());
        r4.add(new Two());
        sinkListedMade1(r1.get(0));
        sinkListedMade2(r2.get(0));
        sinkMadeBeside1(r3.get(0));
        sinkMadeBeside2(r4.get(0));
    }

    /**
     * The same first statements in another method.
     */
    static void notListed() {
        List<Object> w1 = Library.newList();
        List<Object> w2 = Library.newList();
        w1.add(new One());
        w2.add(new Two());
        sinkElsewhere1(w1.get(0));
        sinkElsewhere2(w2.get(0));
    }

    static void sinkListed1(Object o) {
    }

    static void sinkListed2(Object o) {
    }

    static void sinkBeside1(Object o) {
    }

    static void sinkBeside2(Object o) {
    }

    static void sinkListedOwn1(Object o) {
    }

    static void sinkListedOwn2(Object o) {
    }

    static void sinkListedMade1(Object o) {
    }

    static void sinkListedMade2(Object o) {
    }

    static void sinkMadeBeside1(Object o) {
    }

    static void sinkMadeBeside2(Object o) {
    }

    static void sinkElsewhere1(Object o) {
    }

    static void sinkElsewhere2(Object o) {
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
     * Objects whose constructor calls a maker.
     */
    static void holders() {
        Holder h1 = new Holder();
        Holder h2 = new Holder();
        h1.put(new One());
        h2.put(new Two());
        sinkHolder1(h1.first());
        sinkHolder2(h2.first());
        // a maker of the JRE
        java.util.Collections.list(java.util.Collections.enumeration(h1.list)).clear();
    }

    static void sinkHolder1(Object o) {
    }

    static void sinkHolder2(Object o) {
    }

    static int left = 3;

    /**
     * A lambda body makes a list, whose own method runs a function of a
     * maker, which starts again: contexts must not grow with the nesting.
     */
    static void nested(Object o) {
        if (left-- <= 0) {
            return;
        }
        java.util.function.Supplier<List<Object>> maker = () -> {
            List<Object> made = new ArrayList<>();
            made.add(o);
            return made;
        };
        List<Object> list = maker.get();
        list.add(o);
        java.util.Collections.unmodifiableList(list).forEach(handlers().get(0));
    }

    /**
     * The function also makes an object under its creation that calls a
     * maker, and calls two makers that call each other.
     */
    static List<java.util.function.Consumer<Object>> handlers() {
        List<java.util.function.Consumer<Object>> made = new ArrayList<>();
        made.add(o -> {
            sinkHandled(o);
            Holder holder = new Holder();
            holder.put(o);
            holder.list.forEach(ContainerOwners::nested);
            Holder.ping(2).forEach(ContainerOwners::nested);
            nested(o);
        });
        return made;
    }

    static void sinkHandled(Object o) {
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

class Holder {
    final List<Object> list;

    Holder() {
        list = make();
    }

    static List<Object> make() {
        return new ArrayList<>();
    }

    static List<Object> ping(int times) {
        return times == 0 ? new ArrayList<>() : pong(times - 1);
    }

    static List<Object> pong(int times) {
        return times == 0 ? new ArrayList<>() : ping(times - 1);
    }

    void put(Object o) {
        list.add(o);
    }

    Object first() {
        return list.get(0);
    }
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
