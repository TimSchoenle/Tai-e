/*
 * Tai-e: A Static Analysis Framework for Java
 *
 * Copyright (C) 2022 Tian Tan <tiantan@nju.edu.cn>
 * Copyright (C) 2022 Yue Li <yueli@nju.edu.cn>
 *
 * This file is part of Tai-e.
 *
 * Tai-e is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * Tai-e is distributed in the hope that it will be useful,but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
 * or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General
 * Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.analysis.pta.core.cs.element;

import org.junit.jupiter.api.Test;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.callgraph.OtherEdge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.InvokeInterface;
import pascal.taie.ir.exp.InvokeSpecial;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.exp.InvokeVirtual;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.ConcurrentModificationException;
import java.util.Iterator;
import java.util.List;
import java.util.NoSuchElementException;
import java.util.Random;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * A call site without an edge or with one plain edge holds no
 * {@link CallSiteEdges}, and answers as a {@link ReferenceCallSiteEdges}
 * that gets the same edges from the start.
 */
class SingleEdgeCallSiteTest {

    private final Context context = new TrieContext.Factory<>().getEmptyContext();

    private final CSMethod caller = new CSMethod(null, context);

    private CSCallSite staticSite() {
        return new CSCallSite(new Invoke(null, new InvokeStatic(null, List.of())),
                context, caller);
    }

    private CSMethod method() {
        return new CSMethod(null, context);
    }

    private static Edge<CSCallSite, CSMethod> plain(CSCallSite site, CSMethod callee) {
        return new Edge<>(CallKind.STATIC, site, callee);
    }

    private static Object stored(CSCallSite site) {
        try {
            Field field = CSCallSite.class.getDeclaredField("edges");
            field.setAccessible(true);
            return field.get(site);
        } catch (ReflectiveOperationException e) {
            throw new AssertionError(e);
        }
    }

    private static final class Other extends OtherEdge<CSCallSite, CSMethod> {
        private Other(CSCallSite site, CSMethod callee) {
            super(site, callee);
        }
    }

    @Test
    void theSetIsCreatedAtTheFirstEdgeBeyondAPlainOne() {
        CSCallSite site = staticSite();
        CSMethod callee = method();
        assertNull(stored(site));
        assertTrue(site.addEdge(plain(site, callee)));
        assertSame(callee, stored(site));
        assertFalse(site.addEdge(plain(site, callee)));
        assertSame(callee, stored(site));
        assertTrue(site.addEdge(plain(site, method())));
        Object set = assertInstanceOf(CallSiteEdges.class, stored(site));
        assertTrue(site.addEdge(plain(site, method())));
        assertSame(set, stored(site));
    }

    @Test
    void anotherFirstEdgeCreatesTheSet() {
        for (int shape = 1; shape <= SHAPES; ++shape) {
            CSCallSite site = staticSite();
            assertTrue(site.addEdge(edge(shape, site, method())));
            assertInstanceOf(CallSiteEdges.class, stored(site), "shape " + shape);
        }
        // no edge of a call site without an invocation is plain
        CSCallSite unknown = new CSCallSite(null, context, caller);
        assertTrue(unknown.addEdge(plain(unknown, method())));
        assertInstanceOf(CallSiteEdges.class, stored(unknown));
    }

    private static final int SHAPES = 6;

    /**
     * @return shape 0: plain; others are not: of another kind, of a
     * subclass, sourced, from another call site.
     */
    private Edge<CSCallSite, CSMethod> edge(int shape, CSCallSite site, CSMethod callee) {
        return switch (shape) {
            case 0 -> plain(site, callee);
            case 1 -> new Edge<>(CallKind.OTHER, site, callee);
            case 2 -> new Edge<>(CallKind.VIRTUAL, site, callee);
            case 3 -> new Other(site, callee);
            case 4 -> new SourcedCallEdgesTest.TestSource(1, 1).edge(site, callee);
            case 5 -> new SourcedCallEdgesTest.TestSource(2, 1).edge(site, callee);
            default -> plain(foreign, callee);
        };
    }

    private final CSCallSite foreign = staticSite();

    /**
     * Short random sequences: every reader answers as the set that held the
     * edges from the first one on.
     */
    @Test
    void shortSequencesMatchTheReferenceSet() {
        Random random = new Random(7);
        int singles = 0;
        for (int round = 0; round < 3_000; ++round) {
            CSCallSite site = staticSite();
            ReferenceCallSiteEdges reference =
                    new ReferenceCallSiteEdges(site, CallKind.STATIC);
            List<CSMethod> callees = List.of(method(), method(), method());
            // the view is taken before the first edge
            Set<Edge<CSCallSite, CSMethod>> view = site.getEdges();
            int count = random.nextInt(14);
            int plainShare = 1 + random.nextInt(10);
            for (int step = 0; step <= count; ++step) {
                String at = "round " + round + " step " + step;
                for (CSMethod callee : callees) {
                    for (int shape = 0; shape <= SHAPES; ++shape) {
                        Edge<CSCallSite, CSMethod> probe = edge(shape, site, callee);
                        assertEquals(reference.contains(probe), view.contains(probe), at);
                        if (probe instanceof SourcedEdge sourced) {
                            assertEquals(reference.contains(probe),
                                    site.hasSourcedEdge(sourced.getSource(), callee), at);
                        }
                    }
                    assertEquals(reference.contains(plain(site, callee)),
                            site.hasPlainEdge(CallKind.STATIC, callee), at);
                    assertFalse(site.hasPlainEdge(CallKind.VIRTUAL, callee), at);
                }
                assertFalse(view.contains("no edge"), at);
                assertEquals(reference.size(), view.size(), at);
                List<Edge<CSCallSite, CSMethod>> want = new ArrayList<>(reference);
                List<Edge<CSCallSite, CSMethod>> got = new ArrayList<>(view);
                assertEquals(want, got, at);
                for (int i = 0; i < want.size(); ++i) {
                    assertSame(want.get(i).getClass(), got.get(i).getClass(), at);
                }
                singles += stored(site) instanceof CSMethod ? 1 : 0;
                int shape = random.nextInt(10) < plainShare ? 0 : 1 + random.nextInt(SHAPES);
                Edge<CSCallSite, CSMethod> edge =
                        edge(shape, site, callees.get(random.nextInt(callees.size())));
                assertEquals(reference.add(edge), site.addEdge(edge), at);
            }
        }
        assertTrue(singles > 1_000, "single edges: " + singles);
    }

    @Test
    void hasPlainEdgeOfANullCalleeIsFalse() {
        CSCallSite site = staticSite();
        assertFalse(site.hasPlainEdge(CallKind.STATIC, null));
        site.addEdge(plain(site, method()));
        assertFalse(site.hasPlainEdge(CallKind.STATIC, null));
        assertThrows(NullPointerException.class, () -> staticSite().addEdge(null));
    }

    /**
     * An iterator fails at the next read after an edge was added, not after
     * a duplicate; one taken over no edge stays at its end.
     */
    @Test
    void theIteratorOfASingleEdgeFailsFast() {
        CSCallSite site = staticSite();
        Iterator<Edge<CSCallSite, CSMethod>> none = site.getEdges().iterator();
        CSMethod callee = method();
        site.addEdge(plain(site, callee));
        assertFalse(none.hasNext());
        assertThrows(NoSuchElementException.class, none::next);

        Iterator<Edge<CSCallSite, CSMethod>> it = site.getEdges().iterator();
        assertTrue(it.hasNext());
        assertFalse(site.addEdge(plain(site, callee)));
        assertEquals(plain(site, callee), it.next());
        assertFalse(it.hasNext());
        assertThrows(NoSuchElementException.class, it::next);

        Iterator<Edge<CSCallSite, CSMethod>> before = site.getEdges().iterator();
        Iterator<Edge<CSCallSite, CSMethod>> read = site.getEdges().iterator();
        read.next();
        site.addEdge(plain(site, method()));
        assertTrue(before.hasNext());
        assertThrows(ConcurrentModificationException.class, before::next);
        assertFalse(read.hasNext());
    }

    @Test
    void aSingleEdgeHasNoSourceCode() {
        EdgeSource source = new SourcedCallEdgesTest.TestSource(1, 1);
        for (int edges = 0; edges <= 3; ++edges) {
            CSCallSite site = new CSCallSite(
                    new Invoke(null, new InvokeStatic(null, List.of())), context, caller) {
                @Override
                public String toString() {
                    return "site"; // the invocation has no method reference to print
                }
            };
            for (int i = 0; i < edges; ++i) {
                site.addEdge(plain(site, method()));
            }
            assertEquals(SourceCodes.ESCAPE, site.codeOf(source));
            assertThrows(IllegalStateException.class, () -> site.sourceByCode(1));
        }
    }

    /**
     * A call site with none, one or two stored edges joins two hubs: the
     * view shows the stored edges, then the announced targets; a hub's plain
     * edge is refused, and neither a join nor a refusal changes what is
     * stored.
     */
    @Test
    void hubEdgesFollowTheStoredOnes() {
        for (int count = 0; count <= 2; ++count) {
            CSCallSite site = staticSite();
            List<Edge<CSCallSite, CSMethod>> want = new ArrayList<>();
            Set<Edge<CSCallSite, CSMethod>> view = site.getEdges();
            for (int i = 0; i < count; ++i) {
                Edge<CSCallSite, CSMethod> edge = plain(site, method());
                assertTrue(site.addEdge(edge));
                want.add(edge);
            }
            Object stored = stored(site);
            CSMethod never = method();
            for (int h = 0; h < 2; ++h) {
                String at = count + " stored, hub " + h;
                CSMethod[] targets = {method(), method()};
                CallHub hub = CallHub.create(site.getCallSite(), targets, 0);
                hub.beginJoin(site);
                for (int shown = 0; shown <= targets.length; ++shown) {
                    if (shown > 0) {
                        hub.announce();
                        want.add(plain(site, targets[shown - 1]));
                    }
                    assertEquals(want, new ArrayList<>(view), at);
                    assertEquals(want.size(), view.size(), at);
                    for (Edge<CSCallSite, CSMethod> edge : want) {
                        assertTrue(view.contains(edge), at);
                    }
                    for (int i = 0; i < targets.length; ++i) {
                        // announced or not, the plain edge is the hub's
                        assertEquals(i < shown, view.contains(plain(site, targets[i])), at);
                        assertTrue(site.hasPlainEdge(CallKind.STATIC, targets[i]), at);
                        assertFalse(site.hasPlainEdge(CallKind.VIRTUAL, targets[i]), at);
                        assertFalse(site.addEdge(plain(site, targets[i])), at);
                    }
                    assertFalse(view.contains(plain(site, never)), at);
                    assertFalse(site.hasPlainEdge(CallKind.STATIC, never), at);
                    assertSame(stored, stored(site), at);
                }
                hub.endJoin();
                assertEquals(want, new ArrayList<>(view), at);
            }
            // further edges are stored, before those of the hubs
            Edge<CSCallSite, CSMethod> late = plain(site, never);
            assertTrue(site.addEdge(late));
            want.add(count, late);
            assertEquals(want, new ArrayList<>(view));
            if (count == 0) {
                assertSame(never, stored(site));
            }
            // an edge to a hub target that is not plain is not the hub's
            Edge<CSCallSite, CSMethod> other = edge(1, site, want.get(count + 1).getCallee());
            assertTrue(site.addEdge(other));
            want.add(count + 1, other);
            assertEquals(want, new ArrayList<>(view));
            assertEquals(count + 6, view.size());
            assertInstanceOf(CallSiteEdges.class, stored(site));
        }
    }

    /**
     * Every kind of invocation has a regular kind, so that a plain edge
     * propagates exceptions: {@link CSMethod#exceptionCallSiteAt} gives its
     * call site, stored or of a hub, without a look at the kind.
     */
    @Test
    void aPlainEdgePropagatesExceptions() {
        Var base = new Var(null, "base", null, 0);
        List<Invoke> invokes = List.of(
                new Invoke(null, new InvokeVirtual(null, base, List.of())),
                new Invoke(null, new InvokeInterface(null, base, List.of())),
                new Invoke(null, new InvokeSpecial(null, base, List.of())),
                new Invoke(null, new InvokeStatic(null, List.of())),
                new Invoke(null, new InvokeDynamic(null, null, null, null, List.of(), List.of())));
        List<CallKind> kinds = new ArrayList<>();
        for (Invoke invoke : invokes) {
            CSCallSite site = new CSCallSite(invoke, context, caller);
            CSCallSite member = new CSCallSite(invoke, context, caller);
            kinds.add(site.plainKind());
            CSMethod callee = method();
            Edge<CSCallSite, CSMethod> edge = new Edge<>(site.plainKind(), site, callee);
            assertTrue(site.addEdge(edge));
            callee.addEdge(edge);
            CallHub hub = CallHub.create(invoke, new CSMethod[] {callee, method()}, 0);
            hub.beginJoin(member);
            hub.announce();
            hub.announce();
            hub.endJoin();
            assertTrue(CSMethod.propagatesExceptions(edge));
            assertSame(site, callee.exceptionCallSiteAt(0));
            assertSame(member, callee.exceptionCallSiteAt(1));
        }
        assertEquals(List.of(CallKind.VIRTUAL, CallKind.INTERFACE, CallKind.SPECIAL,
                CallKind.STATIC, CallKind.DYNAMIC), kinds);
    }

    @Test
    void theKindOfTheCallSiteIsThatOfItsInvocation() {
        CSMethod callee = method();
        CSCallSite virtual = new CSCallSite(new Invoke(null, new InvokeVirtual(null,
                new Var(null, "base", null, 0), List.of())), context, caller);
        assertSame(CallKind.VIRTUAL, virtual.plainKind());
        Edge<CSCallSite, CSMethod> edge = virtual.plainEdgeTo(callee);
        assertSame(CallKind.VIRTUAL, edge.getKind());
        assertSame(virtual, edge.getCallSite());
        assertTrue(virtual.isPlainEdge(edge));
        assertFalse(virtual.isPlainEdge(plain(virtual, callee)));
        virtual.addEdge(edge);
        assertSame(callee, stored(virtual));
        assertNull(new CSCallSite(null, context, caller).plainKind());
    }
}
