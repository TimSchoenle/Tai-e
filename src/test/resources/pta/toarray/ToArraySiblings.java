import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashSet;
import java.util.LinkedList;
import java.util.List;
import java.util.Set;
import java.util.Vector;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.function.IntFunction;
import java.util.stream.Stream;

/**
 * Fixture of ToArrayElementsTest (s119 fx48): the other JDK copy and
 * transfer routines that make a typed array; each passes a zero-length
 * typed array (or a generator) and its sink receives one element read from
 * the returned array.
 */
public class ToArraySiblings {

    static class G {
    }

    static class H {
    }

    static class I {
    }

    static class J {
    }

    static class K {
    }

    static class L {
    }

    static class M {
    }

    static class N {
    }

    static class O {
    }

    static class P {
    }

    public static void main(String[] args) {
        // HashSet.toArray(T[]) (HashMap.prepareArray)
        Set<G> g = new HashSet<>();
        g.add(new G());
        useG(g.toArray(new G[0])[0]);

        // ArrayDeque.toArray(T[])
        ArrayDeque<H> h = new ArrayDeque<>();
        h.add(new H());
        useH(h.toArray(new H[0])[0]);

        // Vector.toArray(T[])
        Vector<I> i = new Vector<>();
        i.add(new I());
        useI(i.toArray(new I[0])[0]);

        // CopyOnWriteArrayList.toArray(T[])
        CopyOnWriteArrayList<J> j = new CopyOnWriteArrayList<>();
        j.add(new J());
        useJ(j.toArray(new J[0])[0]);

        // Arrays.copyOfRange(T[], int, int)
        K[] k = {new K()};
        useK(Arrays.copyOfRange(k, 0, 1)[0]);

        // LinkedList.toArray(T[])
        LinkedList<L> l = new LinkedList<>();
        l.add(new L());
        useL(l.toArray(new L[0])[0]);

        // ImmutableCollections.List12.toArray(T[])
        List<M> m = List.of(new M(), new M());
        useM(m.toArray(new M[0])[0]);

        // ImmutableCollections.ListN.toArray(T[]) (three elements)
        List<P> p = List.of(new P(), new P(), new P());
        useP(p.toArray(new P[0])[0]);

        // Collections.unmodifiableList(..).toArray(T[])
        List<N> n = new ArrayList<>();
        n.add(new N());
        useN(Collections.unmodifiableList(n).toArray(new N[0])[0]);

        // Stream.toArray(IntFunction)
        O[] o = Stream.of(new O()).toArray(new IntFunction<O[]>() {
            @Override
            public O[] apply(int size) {
                return new O[size];
            }
        });
        useO(o[0]);
    }

    static void useG(Object x) {
    }

    static void useH(Object x) {
    }

    static void useI(Object x) {
    }

    static void useJ(Object x) {
    }

    static void useK(Object x) {
    }

    static void useL(Object x) {
    }

    static void useM(Object x) {
    }

    static void useN(Object x) {
    }

    static void useO(Object x) {
    }

    static void useP(Object x) {
    }
}
