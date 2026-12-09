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

package pascal.taie.analysis.pta.gson;

import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.util.Indexer;

import java.util.Arrays;
import java.util.function.Supplier;

/**
 * The transfer of argument 0 into {@code UnsafeAllocator#newInstance(Class)}
 * at S1 (option {@code gson-read-closure}): drops the Class objects of the
 * classes with a class file that the keep set leaves out
 * ({@link GsonReadClosure#dropsClassObject}); every other object passes.
 * The answer is kept per object index (objects of one solve are never
 * replaced).
 */
public final class KeepSetFilter implements Transfer {

    private static final byte UNKNOWN = 0;

    private static final byte PASS = 1;

    private static final byte DROP = 2;

    private final GsonReadClosure closure;

    private final Indexer<CSObj> indexer;

    private final Supplier<PointsToSet> ptsFactory;

    private byte[] answers = new byte[0];

    public KeepSetFilter(GsonReadClosure closure, Indexer<CSObj> indexer,
                         Supplier<PointsToSet> ptsFactory) {
        this.closure = closure;
        this.indexer = indexer;
        this.ptsFactory = ptsFactory;
    }

    /**
     * @return the input itself if no object is dropped (consumers only read
     * it), else a new set of the objects that pass, in the input's order.
     */
    @Override
    public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
        boolean dropsAny = false;
        for (CSObj o : input) {
            if (drops(o)) {
                dropsAny = true;
                break;
            }
        }
        if (!dropsAny) {
            return input;
        }
        PointsToSet result = ptsFactory.get();
        for (CSObj o : input) {
            if (!drops(o)) {
                result.addObject(o);
            }
        }
        return result;
    }

    boolean drops(CSObj o) {
        int index = indexer.getIndex(o);
        byte[] known = answers;
        if (index < known.length && known[index] != UNKNOWN) {
            return known[index] == DROP;
        }
        boolean dropped = closure.dropsClassObject(o.getObject());
        if (index >= known.length) {
            known = Arrays.copyOf(known, Math.max(index + 1, 2 * known.length));
            answers = known;
        }
        known[index] = dropped ? DROP : PASS;
        return dropped;
    }

    @Override
    public String toString() {
        return "KeepSetFilter";
    }
}
