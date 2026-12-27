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

package pascal.taie.frontend.java;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.Comparator;
import java.util.List;
import java.util.Objects;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * The numbers and the order of the variables of a body do not depend on the
 * run, and every variable has its number.
 */
public class VarOrderTest {

    /**
     * {@code LineNumber#preciseCompare} has variables made for inserted
     * casts, after the others were numbered.
     */
    @ParameterizedTest
    @ValueSource(strings = {"LineNumber", "AllInOne", "CollectionTest"})
    void everyVariableIsNumberedByItsPosition(String mainClass) {
        for (JMethod method : build("src/test/resources/world", mainClass).getDeclaredMethods()) {
            if (method.isAbstract() || method.isNative()) {
                continue;
            }
            IR ir = method.getIR();
            for (int i = 0; i < ir.getVars().size(); i++) {
                assertEquals(i, ir.getVars().get(i).getIndex(),
                        ir.getVars().get(i) + " of " + method);
            }
        }
    }

    @Test
    void returnVariablesAreInTheOrderOfTheirNumbers() {
        JClass main = build("src/test/resources/frontend/java/entry", "ManyReturns");
        List<Var> returned = Objects.requireNonNull(main.getDeclaredMethod("pick"))
                .getIR().getReturnVars();
        assertEquals(8, returned.size());
        assertEquals(returned.stream().sorted(Comparator.comparingInt(Var::getIndex)).toList(),
                returned);
    }

    private static JClass build(String classPath, String mainClass) {
        Main.buildWorld("-cp", classPath, "-m", mainClass);
        return Objects.requireNonNull(World.get().getClassHierarchy().getClass(mainClass));
    }
}
