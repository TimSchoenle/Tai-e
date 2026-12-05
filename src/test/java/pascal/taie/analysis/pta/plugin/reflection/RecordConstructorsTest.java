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

package pascal.taie.analysis.pta.plugin.reflection;

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;

import java.util.List;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-record-constructors} (fixture
 * {@code reflsound/RecordLookup}).
 */
class RecordConstructorsTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "RecordLookup";

    private static final String POINT = "<RecordLookup$Point: void <init>(java.lang.Object)>";

    private static final String PLAIN = "<RecordLookup$Plain: void <init>(java.lang.Object)>";

    private static final String CAUGHT = "<RecordLookup$Caught: void <init>(java.lang.Object)>";

    private static final String PLAIN2 = "<RecordLookup$Plain2: void <init>(java.lang.Object)>";

    private static final String PLAIN3 = "<RecordLookup$Plain3: void <init>(java.lang.Object)>";

    @Test
    void withoutTheOptionEveryClassIsLookedUp() {
        Set<String> off = reached(run(false, "-1"));
        assertTrue(off.containsAll(Set.of(POINT, PLAIN, CAUGHT, PLAIN2)), off::toString);
    }

    @Test
    void aGuardedLookupGivesOnlyRecordConstructors() {
        // asserted at the call of the constructor that canonical looked up,
        // not over all reached methods: the JDK library may reach Plain's
        // constructor by its own lookups, depending on the analysed JDK
        Set<String> callees = calleesOfTheConstructorFrom("canonical", run(true, "-1"));
        assertTrue(callees.contains(POINT), callees::toString);
        assertFalse(callees.contains(PLAIN), callees::toString);
    }

    @Test
    void aLookupWhoseNullPointerExceptionIsCaughtKeepsEveryClass() {
        assertTrue(reached(run(true, "-1")).contains(CAUGHT));
    }

    @Test
    void aMethodVariableHoldingAnotherMethodGivesTheClassesBack() {
        assertTrue(reached(run(true, "-1")).contains(PLAIN2));
    }

    /**
     * R1: the variable of the Method.invoke result is assigned a second
     * time, so the length may read that value instead.
     */
    @Test
    void aResultVariableAssignedTwiceGivesTheClassesBack() {
        Set<String> on = reached(run(true, "-1"));
        assertTrue(on.contains(PLAIN3), on::toString);
    }

    @Test
    void theOptionIsRefusedWithLazyMembers() {
        assertThrows(ConfigException.class, () -> run(true, "0"));
    }

    private static PointerAnalysisResult run(boolean records, String lazy) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-members-lazy:" + lazy,
                "reflection-record-constructors:" + records);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * The callees of main's {@code newInstance} call whose receiver is the
     * result of the call of {@code lookup}.
     */
    private static Set<String> calleesOfTheConstructorFrom(String lookup, PointerAnalysisResult pta) {
        List<Invoke> invokes = World.get().getClassHierarchy().getClass(MAIN)
                .getDeclaredMethod("main").getIR().invokes(false).toList();
        Set<Var> looked = invokes.stream()
                .filter(i -> i.getMethodRef().getName().equals(lookup) && i.getLValue() != null)
                .map(Invoke::getLValue)
                .collect(Collectors.toSet());
        List<Invoke> calls = invokes.stream()
                .filter(i -> i.getMethodRef().getName().equals("newInstance")
                        && i.getInvokeExp() instanceof InvokeInstanceExp exp && looked.contains(exp.getBase()))
                .toList();
        assertEquals(1, calls.size(), invokes::toString);
        return pta.getCallGraph().getCalleesOf(calls.get(0)).stream()
                .map(JMethod::getSignature)
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static Set<String> reached(PointerAnalysisResult pta) {
        return pta.getCallGraph().reachableMethods()
                .map(m -> m.getSignature())
                .collect(Collectors.toCollection(TreeSet::new));
    }
}
