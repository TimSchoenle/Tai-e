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

package pascal.taie.analysis.pta;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The object of a constructor reference goes only to a call result whose
 * type it fits (fixture {@code lambda/LambdaNewResultType}): the run time's
 * spun lambda class casts to its functional method's return type, so an
 * object outside it is a fact of an imprecise lambda object only. The
 * constructor edge and the object in the constructor's this stay.
 */
class LambdaNewResultTypeTest {

    private static final String MAIN = "LambdaNewResultType";

    private static final String VERIFY = "spd.lambda.verify";

    private PointerAnalysisResult pta;

    @BeforeEach
    void run() {
        run("");
    }

    private void run(String options) {
        Main.main("-cp", "src/test/resources/pta/lambda", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:true;cs:ci;"
                        + "handle-invokedynamic:true;" + options);
        pta = World.get().getResult(PointerAnalysis.ID);
    }

    @Test
    void theChainedCallResultHoldsOnlyTheObjectThatFitsItsType() {
        assertEquals(Set.of(MAIN + "$Optic"), types(resultOf("make")));
    }

    @Test
    void aFittingObjectOfADirectCallIsInTheResult() {
        assertEquals(Set.of(MAIN + "$Table"), types(resultOf("get")));
    }

    /**
     * The verify mode checks the facts of each call of a constructor
     * reference, the result among them, with the repeated calls skipped.
     */
    @Test
    void theVerifyModeAcceptsTheFilteredResult() {
        System.setProperty(VERIFY, "true");
        try {
            run("lambda-edge-prefilter:true;lambda-skip-repeated-call:true");
        } finally {
            System.clearProperty(VERIFY);
        }
        assertEquals(Set.of(MAIN + "$Optic"), types(resultOf("make")));
    }

    @Test
    void theConstructorOfTheObjectOutsideIsStillCalledWithIt() {
        JMethod ctor = method(MAIN + "$Table", "<init>", 1);
        assertTrue(pta.getCallGraph().getCallersOf(ctor).stream()
                        .anyMatch(site -> site.getMethodRef().getName().equals("make")),
                () -> "callers " + pta.getCallGraph().getCallersOf(ctor));
        assertEquals(Set.of(MAIN + "$Table"),
                types(pta.getPointsToSet(ctor.getIR().getThis())));
    }

    private Var resultOf(String calledName) {
        JMethod main = method(MAIN, "main", 1);
        return main.getIR().invokes(false)
                .filter(invoke -> invoke.getMethodRef().getName().equals(calledName))
                .map(Invoke::getResult)
                .filter(Objects::nonNull)
                .findFirst()
                .orElseThrow(() -> new AssertionError("no call of " + calledName));
    }

    private static JMethod method(String className, String name, int params) {
        JClass jclass = Objects.requireNonNull(World.get().getClassHierarchy().getClass(className),
                className);
        return jclass.getDeclaredMethods().stream()
                .filter(m -> m.getName().equals(name) && m.getParamCount() == params)
                .findFirst()
                .orElseThrow(() -> new AssertionError("no " + className + "." + name));
    }

    private Set<String> types(Var var) {
        return types(pta.getPointsToSet(var));
    }

    private static Set<String> types(Set<Obj> objs) {
        return objs.stream()
                .map(obj -> obj.getType().getName())
                .collect(Collectors.toCollection(TreeSet::new));
    }
}
