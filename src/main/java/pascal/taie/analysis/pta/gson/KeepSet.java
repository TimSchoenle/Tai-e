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

package pascal.taie.analysis.pta.gson;

import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.generics.ArrayTypeGSignature;
import pascal.taie.language.generics.BaseType;
import pascal.taie.language.generics.ClassGSignature;
import pascal.taie.language.generics.ClassTypeGSignature;
import pascal.taie.language.generics.ReferenceTypeGSignature;
import pascal.taie.language.generics.TypeArgument;
import pascal.taie.language.generics.TypeGSignature;
import pascal.taie.language.generics.TypeParameter;
import pascal.taie.language.generics.TypeVariableGSignature;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.Collection;
import java.util.Deque;
import java.util.Set;

/**
 * The keep set of option {@code gson-read-closure} (premise S118-P7): the
 * seeds and the {@code @JsonAdapter} value classes, closed over
 * <ul>
 * <li>the superclass and the interfaces of a class, and every class named
 * in its generic superclass and interface signatures and in the bounds of
 * its type parameters (ruling R1: gson walks the generic supertypes);</li>
 * <li>for every field gson does not exclude (the modifiers of
 * {@code Excluder#<init>}, synthetic fields), every class named in its
 * descriptor and its generic signature: type arguments, both wildcard
 * bounds, owner types, array element types;</li>
 * <li>every dimension of an array type (ruling R2: {@code Foo[][]} keeps
 * {@code Foo[][]}, {@code Foo[]} and {@code Foo}).</li>
 * </ul>
 * No subtype is added: on the read side gson makes the declared type
 * itself. A class without a class file (phantom) and an array of a type
 * variable stand the option down: the classes gson would make there are
 * not known. Every such failure is recorded and the closure goes on, so
 * that one log shows every reason.
 */
final class KeepSet {

    /**
     * The modifier bits a gson exclusion mask may hold
     * ({@link java.lang.reflect.Modifier}).
     */
    static final int KNOWN_MODIFIERS = java.lang.reflect.Modifier.PUBLIC
            | java.lang.reflect.Modifier.PRIVATE | java.lang.reflect.Modifier.PROTECTED
            | java.lang.reflect.Modifier.STATIC | java.lang.reflect.Modifier.FINAL
            | java.lang.reflect.Modifier.VOLATILE | java.lang.reflect.Modifier.TRANSIENT;

    private final TypeSystem typeSystem;

    /**
     * The fields with one of these modifiers are left out, or -1 when every
     * field is kept (rule SD6).
     */
    private final int excludedModifiers;

    private final Set<Type> keep = Sets.newSet();

    private final Deque<JClass> work = new ArrayDeque<>();

    private final StandDowns failures;

    private KeepSet(TypeSystem typeSystem, int excludedModifiers, StandDowns failures) {
        this.typeSystem = typeSystem;
        this.excludedModifiers = excludedModifiers;
        this.failures = failures;
    }

    /**
     * @param excludedModifiers the exclusion mask of gson's Excluder, or -1
     *                          to keep every field
     * @param failures          receives every failure (SD-PHANTOM, SD-R2,
     *                          SD-SIGNATURE)
     * @return the keep set; complete only if no failure was recorded
     */
    static Set<Type> close(TypeSystem typeSystem, Collection<Type> start,
                           int excludedModifiers, StandDowns failures) {
        KeepSet set = new KeepSet(typeSystem, excludedModifiers, failures);
        for (Type t : start) {
            set.add(t);
        }
        while (!set.work.isEmpty()) {
            set.expand(set.work.poll());
        }
        return set.keep;
    }

    private void add(Type type) {
        if (type instanceof ArrayType array) {
            if (keep.add(array)) {
                add(array.elementType());
            }
        } else if (type instanceof ClassType classType && keep.add(classType)) {
            JClass c = classType.getJClass();
            if (c == null || c.isPhantom()) {
                failures.add(new StandDown("SD-PHANTOM", "the keep set reaches " + classType
                        + ", which is not loaded"));
                return;
            }
            work.add(c);
        }
    }

    private void expand(JClass c) {
        JClass superClass = c.getSuperClass();
        if (superClass != null) {
            add(superClass.getType());
        }
        for (JClass i : c.getInterfaces()) {
            add(i.getType());
        }
        ClassGSignature sig = c.getGSignature();
        if (sig != null) {
            addNames(sig.getSuperClass(), false);
            for (ClassTypeGSignature i : sig.getSuperInterfaces()) {
                addNames(i, false);
            }
            for (TypeParameter p : sig.getTypeParams()) {
                addNames(p.getClassBound(), false);
                for (ReferenceTypeGSignature bound : p.getInterfaceBounds()) {
                    addNames(bound, false);
                }
            }
        }
        for (JField f : c.getDeclaredFields()) {
            if (isRead(f)) {
                add(f.getType());
                ReferenceTypeGSignature fieldSig = f.getGSignature();
                if (fieldSig != null) {
                    addNames(fieldSig, false);
                }
            }
        }
    }

    /**
     * @return whether gson may read the field (Excluder#excludeField: the
     * modifier mask, synthetic fields).
     */
    private boolean isRead(JField f) {
        if (excludedModifiers < 0) {
            return true;
        }
        return !f.getModifiers().contains(Modifier.SYNTHETIC)
                && (modifierBits(f.getModifiers()) & excludedModifiers) == 0;
    }

    static int modifierBits(Set<Modifier> modifiers) {
        int bits = 0;
        for (Modifier m : modifiers) {
            bits |= switch (m) {
                case PUBLIC -> java.lang.reflect.Modifier.PUBLIC;
                case PRIVATE -> java.lang.reflect.Modifier.PRIVATE;
                case PROTECTED -> java.lang.reflect.Modifier.PROTECTED;
                case STATIC -> java.lang.reflect.Modifier.STATIC;
                case FINAL -> java.lang.reflect.Modifier.FINAL;
                case VOLATILE -> java.lang.reflect.Modifier.VOLATILE;
                case TRANSIENT -> java.lang.reflect.Modifier.TRANSIENT;
                default -> 0;
            };
        }
        return bits;
    }

    private void addNames(ReferenceTypeGSignature sig, boolean typeVariableFails) {
        Set<Type> named;
        try {
            named = names(sig, typeVariableFails);
        } catch (StandDown e) {
            failures.add(e);
            return;
        }
        for (Type t : named) {
            add(t);
        }
    }

    /**
     * @param typeVariableFails whether a type variable at any depth stands
     *                          down (seeds); else only an array of one does
     * @return every type the signature names: each class with its owner
     * types, at any depth (type arguments, both wildcard bounds, array
     * element types) and every array type at every dimension.
     */
    Set<Type> names(ReferenceTypeGSignature sig, boolean typeVariableFails)
            throws StandDown {
        Set<Type> out = Sets.newSet();
        collect(sig, typeVariableFails, out);
        return out;
    }

    static Set<Type> names(TypeSystem typeSystem, ReferenceTypeGSignature sig,
                           boolean typeVariableFails) throws StandDown {
        return new KeepSet(typeSystem, -1, new StandDowns()).names(sig, typeVariableFails);
    }

    private void collect(TypeGSignature sig, boolean typeVariableFails, Set<Type> out)
            throws StandDown {
        if (sig instanceof ClassTypeGSignature classSig) {
            String packageName = classSig.getPackageName();
            String prefix = packageName == null ? "" : packageName + ".";
            boolean first = true;
            for (ClassTypeGSignature.SimpleClassTypeGSignature simple
                    : classSig.getSignatures()) {
                prefix = prefix + (first ? "" : "$") + simple.className();
                first = false;
                out.add(typeSystem.getClassType(prefix));
                for (TypeArgument arg : simple.typeArgs()) {
                    ReferenceTypeGSignature argSig = arg.getGSignature();
                    if (argSig != null) {
                        collect(argSig, typeVariableFails, out);
                    }
                }
            }
        } else if (sig instanceof ArrayTypeGSignature arraySig) {
            Type base = erasure(arraySig.getBaseTypeGSignature(), arraySig);
            collect(arraySig.getBaseTypeGSignature(), typeVariableFails, out);
            out.add(typeSystem.getArrayType(base, arraySig.getDimensions()));
        } else if (sig instanceof TypeVariableGSignature variable) {
            if (typeVariableFails) {
                throw new StandDown("SD5", "type variable " + variable.getTypeName()
                        + " in a TypeToken signature");
            }
        } else if (!(sig instanceof BaseType)) {
            throw new StandDown("SD-SIGNATURE", "unexpected signature " + sig);
        }
    }

    private Type erasure(TypeGSignature base, ArrayTypeGSignature arraySig) throws StandDown {
        if (base instanceof BaseType primitive) {
            return typeSystem.getPrimitiveType(primitive.toString());
        }
        if (base instanceof ClassTypeGSignature classSig) {
            return typeSystem.getClassType(binaryName(classSig));
        }
        throw new StandDown("SD-R2", "array of a type variable " + arraySig);
    }

    private static String binaryName(ClassTypeGSignature classSig) {
        StringBuilder sb = new StringBuilder();
        String packageName = classSig.getPackageName();
        if (packageName != null) {
            sb.append(packageName).append('.');
        }
        boolean first = true;
        for (ClassTypeGSignature.SimpleClassTypeGSignature simple : classSig.getSignatures()) {
            if (!first) {
                sb.append('$');
            }
            sb.append(simple.className());
            first = false;
        }
        return sb.toString();
    }
}
