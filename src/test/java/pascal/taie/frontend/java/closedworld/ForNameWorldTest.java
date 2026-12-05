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

package pascal.taie.frontend.java.closedworld;

import org.junit.jupiter.api.Test;
import pascal.taie.World;
import pascal.taie.analysis.Tests;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * A class that only a constant string of a {@code Class.forName} or
 * {@code loadClass} call names joins the closed world, and the analysis
 * reaches its methods.
 */
class ForNameWorldTest {

    @Test
    void aClassNamedOnlyByAForNameConstantIsInTheWorldAndReached() {
        Tests.testPTA(false, "forname", "ForNameMain", "reflection-inference:string-constant");
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        for (String name : new String[]{"NamedOnly", "ByLoader"}) {
            JClass c = hierarchy.getClass(name);
            assertNotNull(c, name);
            assertFalse(c.isPhantom(), name);
        }
        assertNull(hierarchy.getClass("NotLoaded"), "named in a method that loads nothing");
        assertNull(hierarchy.getClass("no.such.Missing"), "a name of no class makes no phantom class");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<String> reached = pta.getCallGraph().reachableMethods()
                .map(JMethod::getSignature)
                .collect(Collectors.toSet());
        assertTrue(reached.contains("<NamedOnly: void <clinit>()>"), "class initializer");
        assertTrue(reached.contains("<NamedOnly: void <init>()>"), "constructor of newInstance");
    }
}
