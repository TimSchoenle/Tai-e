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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.TestCallSites;
import pascal.taie.ir.exp.InvokeDynamic;

import java.util.List;

/**
 * The time per operation of {@link ChainedCalls} and of
 * {@link OldChainedCalls}. Run by hand on an idle host, each table in its own
 * JVM so that the calls of one do not shape the compiled code of the other:
 * {@code ChainedCallsBench old|new [pairs, default 10000000] [rounds]}.
 */
final class ChainedCallsBench {

    private static final int SOURCES = 1000;

    /** A prime above every number of pairs, the stride of the pair order. */
    private static final long STRIDE = 1_000_000_007;

    private final CSCallSite[] sites;

    private final LambdaSource[] sources = new LambdaSource[SOURCES];

    private final int pairs;

    private ChainedCallsBench(int pairs) {
        this.pairs = pairs;
        sites = new CSCallSite[pairs / SOURCES];
        Context context = new Context() {
            @Override
            public int getLength() {
                return 0;
            }

            @Override
            public Object getElementAt(int i) {
                throw new IndexOutOfBoundsException(i);
            }
        };
        InvokeDynamic indy = new InvokeDynamic(null, null, "m", null, List.of(), List.of());
        // the codes are drawn here, so that no operation draws one
        int codes = 0;
        for (int i = 0; i < sites.length; ++i) {
            sites[i] = TestCallSites.detached(context);
            codes ^= System.identityHashCode(sites[i]);
        }
        for (int i = 0; i < SOURCES; ++i) {
            sources[i] = new LambdaSource(indy, context);
            codes ^= System.identityHashCode(sources[i]);
        }
        System.out.println("codes " + codes);
    }

    public static void main(String[] args) {
        if (args.length < 1 || !args[0].equals("old") && !args[0].equals("new")) {
            throw new IllegalArgumentException("old|new [pairs] [rounds]");
        }
        int pairs = args.length > 1 ? Integer.parseInt(args[1]) : 10_000_000;
        int rounds = args.length > 2 ? Integer.parseInt(args[2]) : 5;
        if (pairs < SOURCES || pairs % SOURCES != 0 || pairs >= STRIDE) {
            throw new IllegalArgumentException("pairs: a multiple of " + SOURCES
                    + " below " + STRIDE + ": " + pairs);
        }
        ChainedCallsBench bench = new ChainedCallsBench(pairs);
        for (int round = 0; round < rounds; ++round) {
            if (args[0].equals("old")) {
                bench.runOld(round);
            } else {
                bench.runNew(round);
            }
        }
    }

    private CSCallSite site(int pair) {
        return sites[pair / SOURCES];
    }

    private LambdaSource source(int pair) {
        return sources[pair % SOURCES];
    }

    /** @return the pair at position {@code i} of the order of the operations. */
    private int pair(int i) {
        return (int) (i * STRIDE % pairs);
    }

    private void runOld(int round) {
        OldChainedCalls calls = new OldChainedCalls();
        long start = System.nanoTime();
        report("old", "add new", round, addOld(calls), pairs, start);
        start = System.nanoTime();
        report("old", "add present", round, addOld(calls), 0, start);
        start = System.nanoTime();
        int found = 0;
        for (int i = 0; i < pairs; ++i) {
            int pair = pair(i);
            found += calls.contains(site(pair), source(pair)) ? 1 : 0;
        }
        report("old", "contains", round, found, pairs, start);
    }

    private int addOld(OldChainedCalls calls) {
        int added = 0;
        for (int i = 0; i < pairs; ++i) {
            int pair = pair(i);
            added += calls.add(site(pair), source(pair)) ? 1 : 0;
        }
        return added;
    }

    private void runNew(int round) {
        ChainedCalls calls = new ChainedCalls();
        long start = System.nanoTime();
        report("new", "add new", round, addNew(calls), pairs, start);
        start = System.nanoTime();
        report("new", "add present", round, addNew(calls), 0, start);
        start = System.nanoTime();
        int found = 0;
        for (int i = 0; i < pairs; ++i) {
            int pair = pair(i);
            found += calls.contains(site(pair), source(pair)) ? 1 : 0;
        }
        report("new", "contains", round, found, pairs, start);
    }

    private int addNew(ChainedCalls calls) {
        int added = 0;
        for (int i = 0; i < pairs; ++i) {
            int pair = pair(i);
            added += calls.add(site(pair), source(pair)) ? 1 : 0;
        }
        return added;
    }

    private void report(String table, String operation, int round, int result,
                        int expected, long start) {
        long nanos = System.nanoTime() - start;
        if (result != expected) {
            throw new IllegalStateException(table + " " + operation + ": " + result
                    + " instead of " + expected);
        }
        System.out.printf("%s round %d %s: %.1f ns per operation%n",
                table, round, operation, (double) nanos / pairs);
    }
}
