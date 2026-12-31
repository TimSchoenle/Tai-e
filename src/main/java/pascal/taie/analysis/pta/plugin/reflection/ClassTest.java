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
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.language.type.VoidType;

/**
 * A test of {@code java.lang.Class} that a class of the program has passed:
 * {@code isAnnotation()}, {@code isInterface()},
 * {@code bound.class.isAssignableFrom(c)}, and, with option
 * {@code class-tests-kinds}, {@code isEnum()}, {@code isArray()} and
 * {@code isPrimitive()}.
 *
 * @param name  the name of the method of {@code Class}
 * @param bound the class of the literal it was called on, null for a test
 *              without one
 */
record ClassTest(String name, @Nullable ClassType bound) {

    static final ClassTest ANNOTATION = new ClassTest("isAnnotation", null);

    static final ClassTest INTERFACE = new ClassTest("isInterface", null);

    static final ClassTest ENUM = new ClassTest("isEnum", null);

    static final ClassTest ARRAY = new ClassTest("isArray", null);

    static final ClassTest PRIMITIVE = new ClassTest("isPrimitive", null);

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
     * {@code isAssignableFrom} and {@code isArray}, a primitive type and
     * {@code void} only {@code isPrimitive}. An annotation type is an
     * interface. The class of an enum constant with a body is no enum, as
     * in the JDK: its superclass is not {@code java.lang.Enum}.
     */
    boolean passes(Type type) {
        if (isMissing(type)) {
            return true;
        }
        if (bound != null) {
            return World.get().getTypeSystem().isSubtype(bound, type);
        }
        if (this.equals(ARRAY)) {
            return type instanceof ArrayType;
        }
        if (this.equals(PRIMITIVE)) {
            return type instanceof PrimitiveType || type instanceof VoidType;
        }
        return type instanceof ClassType classType && passes(classType.getJClass());
    }

    private boolean passes(JClass jclass) {
        if (this.equals(ENUM)) {
            JClass superclass = jclass.getSuperClass();
            return Modifier.hasEnum(jclass.getModifiers()) && superclass != null
                    && superclass.getName().equals("java.lang.Enum");
        }
        return this.equals(ANNOTATION)
                ? Modifier.hasAnnotation(jclass.getModifiers()) : jclass.isInterface();
    }

    /**
     * The literal of a class also stands for the class of an object that is
     * known by its declared type only, so for that of any subtype.
     *
     * @return whether a class that the literal of {@code type} can stand for
     * passes. No object has an interface as its class. An object known as
     * {@code Object}, as {@code Proxy} or by an interface can have a class
     * made at run time (a proxy, a lambda) with any interface; such a class
     * may come into the world after this question, so it is not looked for;
     * it is no enum. For {@code isEnum()} the literals of {@code Object},
     * {@code Enum} and the interfaces of enums pass for this reason, which
     * is more than the JDK lets pass where the literal stands for the class
     * itself; for {@code isArray()} those of the supertypes of arrays do.
     */
    boolean mayPass(Type type) {
        if (passes(type) || !(type instanceof ClassType classType)) {
            return passes(type);
        }
        TypeSystem types = World.get().getTypeSystem();
        if (this.equals(ARRAY)) {
            return types.isSubtype(type, types.getArrayType(types.getClassType(ClassNames.OBJECT), 1));
        }
        JClass jclass = classType.getJClass();
        if (this.equals(ENUM)) {
            return World.get().getClassHierarchy().getAllSubclassesOf(jclass).stream().anyMatch(this::passes);
        }
        if (bound == null) {
            return false;
        }
        if (jclass.isInterface() && isProxy(bound) || bound.getJClass().isInterface()
                && (jclass.isInterface() || isProxy(type) || jclass.getSuperClass() == null)) {
            return true;
        }
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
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
