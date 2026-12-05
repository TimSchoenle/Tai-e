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

package pascal.taie.analysis.pta.plugin;

import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.PointerDescriptor;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;

import static pascal.taie.analysis.graph.flowgraph.FlowKind.STATIC_LOAD;
import static pascal.taie.analysis.graph.flowgraph.FlowKind.STATIC_STORE;
import static pascal.taie.language.classes.Signatures.REFERENCE_INIT;
import static pascal.taie.language.classes.Signatures.REFERENCE_PENDING;

/**
 * Models GC behavior that it assigns every reference to Reference.pending.
 * As a result, Reference.pending can point to every reference.
 * The ReferenceHandler takes care of enqueueing the references in a
 * reference queue. If we do not model this GC behavior, Reference.pending
 * points to nothing, and finalize() methods won't get invoked.
 * Since Java 25 there is no such field: the native method
 * Reference.getAndClearReferencePendingList() returns the references.
 */
public class ReferenceHandler implements Plugin {

    private static final PointerDescriptor PENDING_REFERENCES = () -> "PendingReferences";

    private Solver solver;

    private CSManager csManager;

    /**
     * This variable of Reference.&lt;init&gt;.
     */
    private JMethod referenceInit;

    /**
     * The static field Reference.pending.
     * This field has been deprecated since Java 9.
     */
    private JField referencePending;

    /**
     * Reference.getAndClearReferencePendingList(), or null if the library has
     * none.
     */
    private JMethod pendingList;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
        csManager = solver.getCSManager();
        referenceInit = solver.getHierarchy()
                .getJREMethod(REFERENCE_INIT);
        referencePending = solver.getHierarchy()
                .getJREField(REFERENCE_PENDING);
        pendingList = solver.getHierarchy().getJREMethod(
                "<java.lang.ref.Reference: java.lang.ref.Reference getAndClearReferencePendingList()>");
    }

    /**
     * @return the pointer of the references that are pending: the static
     * field, or one for the native method. It is not made before a method that
     * uses it is reachable, as it would be a pointer of the result otherwise.
     */
    private Pointer pendingReferences() {
        return referencePending == null
                ? csManager.getMockPointer(
                        PENDING_REFERENCES, "<pending-references>",
                        referenceInit.getDeclaringClass().getType())
                : csManager.getStaticField(referencePending);
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (csMethod.getMethod().equals(referenceInit)) {
            CSVar initThis = csManager.getCSVar(
                    csMethod.getContext(), referenceInit.getIR().getThis());
            solver.addPFGEdge(initThis, pendingReferences(), STATIC_STORE);
        } else if (csMethod.getMethod().equals(pendingList)) {
            for (Var result : pendingList.getIR().getReturnVars()) {
                solver.addPFGEdge(pendingReferences(),
                        csManager.getCSVar(csMethod.getContext(), result), STATIC_LOAD);
            }
        }
    }
}
