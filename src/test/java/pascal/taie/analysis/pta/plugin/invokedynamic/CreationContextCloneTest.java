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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.selector.KLimitingSelector;
import pascal.taie.language.classes.JMethod;

import java.util.Objects;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * A method reference to a method that clones an array, with array copies per
 * call site: a creation context holds no object of its own, so the clone
 * gives nothing there, and the calls enter the body in their other contexts,
 * where it does. No element is lost. Fixture {@code pta/copies/EnumMaker}.
 */
class CreationContextCloneTest {

    /**
     * Hybrid contexts for the methods of the program, none for the library.
     */
    public static final class ProgramHybrid extends KLimitingSelector<Object> {

        public ProgramHybrid(int k, int hk) {
            super(k, hk);
        }

        @Override
        public Context selectContext(CSCallSite callSite, JMethod callee) {
            Context caller = callSite.getContext();
            if (!callee.isApplication()) {
                return getEmptyContext();
            }
            return caller.getLength() == 0
                    ? factory.append(caller, callSite.getCallSite(), limit) : caller;
        }

        @Override
        public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
            return callee.isApplication()
                    ? factory.append(recv.getContext(), recv.getObject(), limit)
                    : getEmptyContext();
        }

        @Override
        public @Nullable Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
            return callee.isApplication() ? lambdaCreationContext(creation) : null;
        }
    }

    private static final String VERIFY_PROPERTY = "spd.lambda.creation.verify";

    private String verifyBefore;

    @BeforeEach
    void verify() {
        verifyBefore = System.setProperty(VERIFY_PROPERTY, "true");
    }

    @AfterEach
    void restore() {
        if (verifyBefore == null) {
            System.clearProperty(VERIFY_PROPERTY);
        } else {
            System.setProperty(VERIFY_PROPERTY, verifyBefore);
        }
    }

    @ParameterizedTest
    @CsvSource({"false,false", "false,true", "true,false", "true,true"})
    void everyElementReachesTheReaders(boolean copies, boolean contexts) {
        Main.main("-cp", "src/test/resources/pta/copies", "-m", "EnumMaker", "-a",
                PointerAnalysis.ID + "=cs:1-" + ProgramHybrid.class.getName() + ";implicit-entries:false;only-app:false;"
                        + "copies-per-call-site:" + copies
                        + ";lambda-creation-contexts:" + (contexts ? "all-static" : "false"));
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        long creations = pta.getCSCallGraph().reachableMethods()
                .filter(m -> m.getMethod().getName().equals("values"))
                .filter(m -> LambdaCreation.isContext(m.getContext()))
                .count();
        assertEquals(contexts ? 2 : 0, creations);
        assertEquals(2, constants(pta, "usePlain", "EnumMaker$Plain"));
        assertEquals(2, constants(pta, "useUsed", "EnumMaker$Used"));
        assertEquals(2, constants(pta, "useDirect", "EnumMaker$Used"));
    }

    /**
     * @return how many constants of the enum reach the parameter of the method
     */
    private static long constants(PointerAnalysisResult pta, String name, String type) {
        JMethod method = Objects.requireNonNull(World.get().getClassHierarchy()
                .getMethod("<EnumMaker: void " + name + "(java.lang.Object)>"));
        return pta.getPointsToSet(method.getIR().getParam(0)).stream()
                .filter(o -> o.getType().getName().equals(type))
                .count();
    }
}
