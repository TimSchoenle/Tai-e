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
import pascal.taie.World;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

/**
 * A test of {@code java.lang.Class} that a class of the program has passed:
 * {@code isAnnotation()}, {@code isInterface()}, or
 * {@code bound.class.isAssignableFrom(c)}.
 *
 * @param name  the name of the method of {@code Class}
 * @param bound the class of the literal it was called on, null for a test
 *              without one
 */
record ClassTest(String name, @Nullable ClassType bound) {

    static final ClassTest ANNOTATION = new ClassTest("isAnnotation", null);

    static final ClassTest INTERFACE = new ClassTest("isInterface", null);

    private static final String ASSIGNABLE = "isAssignableFrom";

    /**
     * @return the test {@code bound.class.isAssignableFrom(c)}, or null when
     * {@code bound} is no class of the world
     */
    static @Nullable ClassTest assignableTo(Type bound) {
        return bound instanceof ClassType type && !isMissing(type) ? new ClassTest(ASSIGNABLE, type) : null;
    }

    /**
     * @return whether {@code type} is a class that is not in the world
     */
    static boolean isMissing(Type type) {
        return type instanceof ClassType classType
                && (classType.getJClass() == null || classType.getJClass().isPhantom());
    }

    /**
     * @return whether the class of {@code type} itself passes. A class that
     * is not in the world does; an array class passes only
     * {@code isAssignableFrom}, a primitive type nothing.
     */
    boolean passes(Type type) {
        if (isMissing(type)) {
            return true;
        }
        if (bound != null) {
            return World.get().getTypeSystem().isSubtype(bound, type);
        }
        return type instanceof ClassType classType && (this.equals(ANNOTATION)
                ? Modifier.hasAnnotation(classType.getJClass().getModifiers())
                : classType.getJClass().isInterface());
    }

    /**
     * The literal of a class also stands for the class of an object that is
     * known by its declared type only, so for that of any subtype.
     *
     * @return whether a class that the literal of {@code type} can stand for
     * passes. No object has an interface as its class. An object known as
     * {@code Object}, as {@code Proxy} or by an interface can have a class
     * made at run time (a proxy, a lambda) with any interface; such a class
     * may come into the world after this question, so it is not looked for.
     */
    boolean mayPass(Type type) {
        if (bound == null || passes(type) || !(type instanceof ClassType classType)) {
            return passes(type);
        }
        JClass jclass = classType.getJClass();
        if (jclass.isInterface() && isProxy(bound) || bound.getJClass().isInterface()
                && (jclass.isInterface() || isProxy(type) || jclass.getSuperClass() == null)) {
            return true;
        }
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        TypeSystem types = World.get().getTypeSystem();
        return hierarchy.getAllSubclassesOf(jclass).stream()
                .anyMatch(subclass -> types.isSubtype(bound, subclass.getType()));
    }

    private static boolean isProxy(Type type) {
        return type.getName().equals("java.lang.reflect.Proxy");
    }

    @Override
    public String toString() {
        return bound == null ? name : bound + "." + name;
    }
}
