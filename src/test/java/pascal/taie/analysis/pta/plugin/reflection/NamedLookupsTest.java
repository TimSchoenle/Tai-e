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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@link NamedLookups} on the fields of {@code NamedLookupSites} and on the
 * serialization methods of {@code ObjectStreamClass}.
 */
class NamedLookupsTest {

    private static final String SITES = "NamedLookupSites";

    private static final String STREAM_CLASS = "java.io.ObjectStreamClass";

    @BeforeAll
    static void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/pta/reflsound", "-m", SITES);
    }

    private static ClassHierarchy hierarchy() {
        return World.get().getClassHierarchy();
    }

    private static Invoke invokeIn(String clazz, String method) {
        JClass c = Objects.requireNonNull(hierarchy().getClass(clazz));
        List<Invoke> calls = Objects.requireNonNull(c.getDeclaredMethod(method)).getIR().invokes(false)
                .filter(i -> i.getMethodRef().getDeclaringClass().getName().equals("java.lang.reflect.Method")
                        && i.getMethodRef().getName().equals("invoke")).toList();
        assertEquals(1, calls.size(), calls::toString);
        return calls.get(0);
    }

    /** As if the classes of the fixture were classes of java.base. */
    private static @Nullable Set<String> namesAt(String method) {
        Invoke invoke = invokeIn(SITES, method);
        return new NamedLookups(hierarchy(), c -> true).namesOf(invoke.getContainer().getIR(),
                ((InvokeInstanceExp) invoke.getInvokeExp()).getBase());
    }

    @Test
    void everyStoreHasAConstantName() {
        assertEquals(Set.of("readResolve"), namesAt("inherited"));
        assertEquals(Set.of("one", "two"), namesAt("twoNames"));
        assertEquals(Set.of("direct"), namesAt("direct"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"parameter", "changedName", "enumerated", "unknownName", "nestedStore", "neverStored",
            "neverStoredOrNamed", "otherLookup", "instanceLookup", "notPrivate"})
    void aMethodOfAnotherOriginHasNoKnownName(String method) {
        assertNull(namesAt(method));
    }

    @ParameterizedTest
    @CsvSource({"invokeWriteObject,writeObject", "invokeReadObject,readObject",
            "invokeReadObjectNoData,readObjectNoData", "invokeWriteReplace,writeReplace",
            "invokeReadResolve,readResolve"})
    void serializationCallsOnlyItsMethod(String site, String name) {
        Invoke invoke = invokeIn(STREAM_CLASS, site);
        TestedMethods tested = new TestedMethods(NamedLookups.of(hierarchy()));
        JMethod open = hierarchy().getMethod(
                "<java.lang.reflect.AccessibleObject: boolean trySetAccessible()>");
        assertTrue(tested.refuses(invoke, Objects.requireNonNull(open)));
        JMethod called = hierarchy().allClasses().flatMap(c -> c.getDeclaredMethods().stream())
                .filter(m -> m.getName().equals(name)).findFirst().orElseThrow();
        assertFalse(tested.refuses(invoke, called));
        assertFalse(new TestedMethods(null).refuses(invoke, open), "without the option");
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void theOptionBoundsTheCalls(boolean option) {
        Main.main("-cp", "src/test/resources/pta/reflsound", "-m", "NamedLookupCalls", "-a",
                "pta=cs:ci;implicit-entries:false;only-app:true;distinguish-string-constants:all;"
                        + "reflection-inference:string-constant;reflection-tested-methods:true;"
                        + "reflection-named-lookups:" + option);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<String> called = pta.getCallGraph().getCalleesOf(invokeIn("NamedLookupCalls", "first"))
                .stream().map(JMethod::getName).filter(Set.of("one", "two")::contains)
                .collect(Collectors.toSet());
        buildWorld();
        assertEquals(option ? Set.of("one") : Set.of("one", "two"), called);
    }

    @Test
    void theOptionNeedsTestedMethods() {
        assertThrows(ConfigException.class, () -> Main.main("-cp", "src/test/resources/pta/reflsound",
                "-m", "NamedLookupCalls", "-a", "pta=cs:ci;implicit-entries:false;only-app:true;"
                        + "reflection-inference:string-constant;reflection-named-lookups:true"));
        buildWorld();
    }

    @Test
    void aPrivateFieldOfTheClassPathIsNotFollowed() {
        JMethod other = Objects.requireNonNull(hierarchy().getClass(SITES)).getDeclaredMethod("direct");
        assertFalse(new TestedMethods(NamedLookups.of(hierarchy()))
                .refuses(invokeIn(SITES, "inherited"), Objects.requireNonNull(other)));
    }
}
