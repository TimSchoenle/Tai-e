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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.frontend.java.classes.DefaultClassLoader;
import pascal.taie.frontend.java.classes.PhantomClassBuilder;
import pascal.taie.frontend.java.classes.PhantomClassSource;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.language.classes.ClassBuilds;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.VoidType;
import pascal.taie.util.collection.MultiMap;

import java.lang.reflect.Field;
import java.util.Collection;
import java.util.EnumSet;
import java.util.List;
import java.util.Objects;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * A class built again while in the class hierarchy keeps its old supertypes
 * there: no receiver type index is used from then on, until the world is
 * reset. Nor is one while the hierarchy has no usable subtype index. Each
 * test has a world of its own.
 */
class RebuiltClassIndexTest {

    private ClassHierarchy hierarchy;

    private JClass iface;

    private JClass changed;

    private MethodRef ref;

    private ReceiverGroups<Type, String> groups;

    private OwnCallTypeIndexes own;

    private ReceiverTypeIndexes drain;

    @BeforeEach
    void buildWorld() {
        Main.buildWorld("-cp", "src/test/resources/world", "--input-classes", "Hierarchy");
        hierarchy = World.get().getClassHierarchy();
        assertFalse(ClassBuilds.rebuiltInHierarchy());
        JClass object = Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT));
        iface = Objects.requireNonNull(hierarchy.getClass("II"));
        changed = new DefaultClassLoader(List.of(new PhantomClassSource("lnx.Changed", false)))
                .loadClass("lnx.Changed");
        build(List.of(iface), () -> {
        });
        hierarchy.addClass(changed);
        // the phantom class dispatches any method of a supertype
        ref = MethodRef.get(iface, "m", List.of(), VoidType.VOID, false);
        groups = new ReceiverGroups<>();
        groups.add(Objects.requireNonNull(hierarchy.getClass("D")).getType(), "o");
        groups.add(changed.getType(), "o");
        own = new OwnCallTypeIndexes(hierarchy, object, 0, 0, Long.MAX_VALUE, null);
        drain = new ReceiverTypeIndexes(hierarchy, object, 0, 0, Long.MAX_VALUE, null);
        // the hierarchy computes its subtypes
        assertTrue(hierarchy.isSubclass(iface, changed));
        assertServes();
    }

    private void assertServes() {
        assertEquals(1, Objects.requireNonNull(own.slotsFor(groups, iface)).count());
        assertEquals(1, Objects.requireNonNull(drain.slotsFor(groups, iface)).count());
    }

    /**
     * Adds two interfaces to {@code hierarchy} that extend each other.
     */
    static void addCycle(ClassHierarchy hierarchy) {
        JClass a = newClass("lnx.CycleA");
        JClass b = newClass("lnx.CycleB");
        buildInterface(a, b);
        buildInterface(b, a);
        hierarchy.addClass(a);
        hierarchy.addClass(b);
    }

    private static JClass newClass(String name) {
        return new DefaultClassLoader(List.of(new PhantomClassSource(name, false)))
                .loadClass(name);
    }

    private static void buildInterface(JClass jclass, JClass superinterface) {
        ClassType type = new ClassType(jclass.getClassLoader(), jclass.getName());
        jclass.build(new PhantomClassBuilder(World.get().getTypeSystem(),
                new PhantomClassSource(jclass.getName(), false)) {

            @Override
            public ClassType getClassType() {
                return type;
            }

            @Override
            public Set<Modifier> getModifiers() {
                return EnumSet.of(Modifier.INTERFACE, Modifier.ABSTRACT);
            }

            @Override
            public Collection<JClass> getInterfaces() {
                return List.of(superinterface);
            }

            @Override
            public boolean isPhantom() {
                return false;
            }
        });
    }

    @AfterEach
    void reset() {
        World.reset();
    }

    private void build(List<JClass> interfaces, Runnable during) {
        ClassType type = World.get().getTypeSystem()
                .getClassType(changed.getClassLoader(), "lnx.Changed");
        changed.build(new PhantomClassBuilder(World.get().getTypeSystem(),
                new PhantomClassSource("lnx.Changed", false)) {

            @Override
            public ClassType getClassType() {
                return type;
            }

            @Override
            public Collection<JClass> getInterfaces() {
                during.run();
                return interfaces;
            }
        });
    }

    private void assertScans() {
        assertNull(own.slotsFor(groups, iface));
        assertNull(drain.slotsFor(groups, iface));
    }

    /**
     * The scan still finds a callee of the removed interface, which an index
     * of the class as it is now would miss.
     */
    @Test
    void aRemovedInterfaceStillDispatchesAsInTheScan() {
        assertNotNull(hierarchy.dispatch(changed.getType(), ref));
        build(List.of(), () -> {
        });
        // the hierarchy computes its subtypes again
        JClass other = new DefaultClassLoader(
                List.of(new PhantomClassSource("lnx.Other", false))).loadClass("lnx.Other");
        new PhantomClassBuilder(World.get().getTypeSystem(),
                new PhantomClassSource("lnx.Other", false)) {
            @Override
            public ClassType getClassType() {
                return World.get().getTypeSystem()
                        .getClassType(other.getClassLoader(), "lnx.Other");
            }
        }.build(other);
        hierarchy.addClass(other);
        assertNotNull(hierarchy.dispatch(changed.getType(), ref));
        ReceiverTypeIndexes.Slots shrunk = Objects.requireNonNull(new ReceiverTypeIndexes.Index(
                groups, Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT)))
                .slotsFor(iface));
        assertEquals(0, shrunk.count(), "the index would not need to be left out");
        assertScans();
        groups.add(other.getType(), "o");
        assertScans();
    }

    /**
     * Already while the class is being built, and after a build that fails.
     */
    @Test
    void noIndexIsUsedDuringTheBuildOrAfterAFailedOne() {
        build(List.of(), () -> {
            assertScans();
            throw new IllegalStateException("the build fails");
        });
        assertTrue(changed.getInterfaces().isEmpty());
        assertScans();
    }

    /**
     * A class added to the hierarchy while it is being built counts as
     * built while in the hierarchy, also if the build started before.
     */
    @Test
    void aClassAddedDuringItsBuildCounts() {
        World.reset();
        Main.buildWorld("-cp", "src/test/resources/world", "--input-classes", "Hierarchy");
        hierarchy = World.get().getClassHierarchy();
        changed = new DefaultClassLoader(List.of(new PhantomClassSource("lnx.Changed", false)))
                .loadClass("lnx.Changed");
        build(List.of(), () -> {
        });
        assertFalse(ClassBuilds.rebuiltInHierarchy());
        build(List.of(), () -> hierarchy.addClass(changed));
        assertTrue(ClassBuilds.rebuiltInHierarchy());
    }

    /**
     * A build left by an error, which is not caught, has set a supertype
     * already, so it counts.
     */
    @Test
    void aBuildLeftByAnErrorCounts() {
        int before = ClassBuilds.count();
        assertThrows(LinkageError.class, () -> build(List.of(), () -> {
            throw new LinkageError("the build is left");
        }));
        assertEquals(before + 1, ClassBuilds.count());
    }

    /**
     * After a class was added every type is visited until a subclass check
     * has computed the subtypes again; to ask for it computes nothing.
     */
    @Test
    void aSubtypeIndexNotBuiltIsScanned() {
        JClass late = newClass("lnx.Late");
        buildInterface(late, iface);
        hierarchy.addClass(late);
        assertFalse(hierarchy.hasUsableSubtypeIndex());
        assertScans();
        assertFalse(hierarchy.hasUsableSubtypeIndex(), "the ask computed the subtypes");
        assertNotNull(hierarchy.dispatch(changed.getType(), ref));
        assertTrue(hierarchy.hasUsableSubtypeIndex());
        assertServes();
    }

    @Test
    void aSubtypeIndexWithACycleIsScanned() {
        addCycle(hierarchy);
        assertUnusable();
    }

    /**
     * A subclass edge to a class that was not added to the hierarchy; not
     * below {@link #iface}, as the hierarchy cannot walk such an edge.
     */
    @Test
    void aSubtypeIndexWithAChildNotAddedIsScanned() throws ReflectiveOperationException {
        JClass late = newClass("lnx.Late");
        buildInterface(late, Objects.requireNonNull(hierarchy.getJREClass("java.io.Closeable")));
        Field f = hierarchy.getClass().getDeclaredField("directSubinterfaces");
        f.setAccessible(true);
        hierarchy.addClass(late);
        JClass missing = newClass("lnx.Missing");
        buildInterface(missing, late);
        @SuppressWarnings("unchecked")
        MultiMap<JClass, JClass> edges = (MultiMap<JClass, JClass>) f.get(hierarchy);
        edges.put(late, missing);
        assertUnusable();
    }

    /**
     * The scan computes a subtype index that is not usable: the types are
     * still visited, with the answers of before.
     */
    private void assertUnusable() {
        assertFalse(hierarchy.hasUsableSubtypeIndex());
        assertScans();
        assertNotNull(hierarchy.dispatch(changed.getType(), ref));
        assertNull(hierarchy.dispatch(groups.keyAt(0), ref));
        assertFalse(hierarchy.hasUsableSubtypeIndex());
        assertScans();
        // not for the indexes' own conditions
        assertFalse(ClassBuilds.rebuiltInHierarchy());
        assertEquals(1, Objects.requireNonNull(new ReceiverTypeIndexes.Index(
                groups, Objects.requireNonNull(hierarchy.getJREClass(ClassNames.OBJECT)))
                .slotsFor(iface)).count());
    }

    @Test
    void theNextWorldStartsAnew() {
        build(List.of(), () -> {
        });
        assertTrue(ClassBuilds.rebuiltInHierarchy());
        World.reset();
        assertFalse(ClassBuilds.rebuiltInHierarchy());
    }
}
