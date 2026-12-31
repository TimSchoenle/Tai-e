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

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.function.Consumer;

/**
 * Option {@code gson-read-targets-kept}: the {@code Field.set} in
 * {@code BoundField#readIntoField} of the pinned gson's
 * {@code ReflectiveTypeAdapterFactory} writes only into objects gson itself
 * made for a read. Its base is the parameter {@code target}; in gson's
 * bytecode {@code readIntoField} is called only by
 * {@code FieldReflectionAdapter#readField} with its accumulator, which
 * {@code Adapter#read} takes from {@code createAccumulator}, that is
 * {@code this.constructor.construct()}. The object constructors are gson's
 * own: the construct sinks of option {@code gson-read-closure} (owner
 * premise S118-P7: only classes of its keep set), the default
 * implementations of {@code Collection} and {@code Map} types (including
 * EnumSet and EnumMap), {@code ThrowingObjectConstructor} (throws) and
 * {@code InstanceCreatorConstructor}, which needs an {@code InstanceCreator}
 * (checked: no class implements one and no class outside gson refers to the
 * type, so no lambda or proxy implements one either). In gson 2.13.2 the
 * last two are lambdas of {@code ConstructorConstructor} with the same
 * bodies: {@code lambda$get$2..4}, {@code lambda$newDefaultConstructor$7, $8}
 * and {@code lambda$newUnsafeAllocator$20} throw a {@code JsonIOException},
 * {@code lambda$get$0, $1} call {@code InstanceCreator#createInstance}; every
 * {@code ObjectConstructor} of 2.13.2 is made by an invokedynamic of
 * {@code ConstructorConstructor} (premise S120-P6 read on gson 2.13.2,
 * 2.14.0 and 2.15.0, owner ruling S124-P15). So at that site a
 * base object whose class has a class file, is not kept and is no
 * {@code Collection} or {@code Map} is dropped.
 * <p>
 * Basis: no code outside gson invokes these methods or builds these objects
 * by reflection, a method handle or Unsafe. Checked: no method reference or
 * method handle constant outside gson names a gson method of the chain
 * ({@link #CHAIN}), no string constant outside gson is one of
 * {@link #CHAIN_STRINGS} or names {@code InstanceCreator} or
 * {@code ObjectConstructor}. The residual (a member found by enumeration or
 * by a name in no class file) has the form of the coordinator ruling S120-C2
 * after owner ruling S118-P25. Without it the analysis's pooled reflective
 * dispatch can pass any object as {@code target}.
 * <p>
 * Checks, any failure stands the option down with one log line: the gson
 * class files are those of the pinned gson (the pins, which also fix the chain
 * {@code Adapter#read} to {@code readField}); option
 * {@code gson-read-closure} holds; one {@code Field.set} in the
 * {@code readIntoField} methods of the subclasses of {@code BoundField},
 * with the parameter {@code target} as its base; inside gson,
 * {@code readIntoField} is called only by a {@code readField} method on its
 * first parameter; no class implements {@code InstanceCreator}; outside
 * gson, no class implements {@code ObjectConstructor} or extends
 * {@code BoundField}, the reflective adapter or {@code UnsafeAllocator}, no
 * Class, NameAndType (invokedynamic included) or MethodType constant refers
 * to {@code InstanceCreator} or {@code ObjectConstructor}, and the constants
 * above.
 */
public final class GsonReadTargets {

    public static final String OPTION = "gson-read-targets-kept";

    private static final Logger logger = LoggerFactory.getLogger(GsonReadTargets.class);

    private static final String FACTORY = "com.google.gson.internal.bind.ReflectiveTypeAdapterFactory";

    private static final String BOUND_FIELD = FACTORY + "$BoundField";

    private static final String ADAPTER = FACTORY + "$Adapter";

    private static final String OBJECT_CONSTRUCTOR = "com.google.gson.internal.ObjectConstructor";

    private static final String INSTANCE_CREATOR = "com.google.gson.InstanceCreator";

    private static final String UNSAFE_ALLOCATOR = "com.google.gson.internal.UnsafeAllocator";

    /**
     * The internal names of InstanceCreator and ObjectConstructor, as they
     * occur in a Class constant or a descriptor.
     */
    private static final String CREATOR_TEXT = INSTANCE_CREATOR.replace('.', '/');

    private static final String CONSTRUCTOR_TEXT = OBJECT_CONSTRUCTOR.replace('.', '/');

    private static final String READ_INTO_FIELD = "readIntoField";

    private static final String READ_FIELD = "readField";

    /**
     * The gson methods of the chain from the object constructors to the
     * site; a constant outside gson naming one stands the option down.
     */
    private static final Set<String> CHAIN = Set.of(READ_INTO_FIELD, READ_FIELD,
            "createAccumulator", "construct", "createInstance", "newInstance");

    /**
     * The names of the chain that a string constant outside gson may not be
     * (the others are too common as names of other libraries' members).
     */
    private static final Set<String> CHAIN_STRINGS = Set.of(READ_INTO_FIELD, READ_FIELD,
            "createAccumulator");

    private final Invoke site;

    private final Set<Type> keep;

    private final TypeSystem typeSystem;

    private final ClassType collection;

    private final ClassType map;

    private GsonReadTargets(Invoke site, Set<Type> keep, TypeSystem typeSystem) {
        this.site = site;
        this.keep = keep;
        this.typeSystem = typeSystem;
        this.collection = typeSystem.getClassType("java.util.Collection");
        this.map = typeSystem.getClassType("java.util.Map");
    }

    /**
     * Runs the checks.
     *
     * @param pins    the result of SD1 ({@link GsonReadClosure#checkPins})
     * @param closure the read closure of this solve, or null without
     *                option {@code gson-read-closure}
     * @return the rule, or null when it stands down (logged)
     */
    public static @Nullable GsonReadTargets build(ClassHierarchy hierarchy, TypeSystem typeSystem,
                                                  GsonReadClosure.PinCheck pins,
                                                  @Nullable GsonReadClosure closure) {
        try {
            GsonReadTargets rule = check(hierarchy, typeSystem, pins, closure);
            logger.info("{}: on, site {} writes only into kept, Collection or Map objects",
                    OPTION, rule.site);
            return rule;
        } catch (StandDown e) {
            logger.info("{} stands down (option off for this solve): {}", OPTION, e.getMessage());
            return null;
        }
    }

    private static GsonReadTargets check(ClassHierarchy hierarchy, TypeSystem typeSystem,
                                         GsonReadClosure.PinCheck pins,
                                         @Nullable GsonReadClosure closure) throws StandDown {
        StandDown failure = pins.failure(OPTION);
        if (failure != null) {
            throw failure;
        }
        return checkAfterPins(hierarchy, typeSystem, closure);
    }

    /**
     * The checks after the pins (which need the class files, so they run
     * before any IR of a gson class is built).
     */
    static GsonReadTargets checkAfterPins(ClassHierarchy hierarchy, TypeSystem typeSystem,
                                          @Nullable GsonReadClosure closure) throws StandDown {
        if (closure == null || !closure.isActive()) {
            throw new StandDown("SD-CLOSURE", "option gson-read-closure is off or stood down");
        }
        List<JClass> gson = hierarchy.allClasses().filter(GsonModel::isGson).toList();
        JClass boundField = gsonClass(hierarchy, BOUND_FIELD);
        Invoke site = site(hierarchy, gson, boundField);
        checkCallers(gson);
        checkHierarchy(hierarchy);
        checkWorld(hierarchy);
        return new GsonReadTargets(site, closure.keepSet(), typeSystem);
    }

    private static JClass gsonClass(ClassHierarchy hierarchy, String name) throws StandDown {
        JClass c = hierarchy.getClass(name);
        if (c == null) {
            throw shape(name + " is missing");
        }
        return c;
    }

    /**
     * @return the one {@code Field.set} in the {@code readIntoField}
     * methods of the subclasses of {@code BoundField}; its base must be the
     * parameter {@code target}
     */
    private static Invoke site(ClassHierarchy hierarchy, List<JClass> gson, JClass boundField)
            throws StandDown {
        List<Invoke> found = new ArrayList<>();
        for (JClass c : gson) {
            if (c == boundField || !hierarchy.isSubclass(boundField, c)) {
                continue;
            }
            for (JMethod m : c.getDeclaredMethods()) {
                if (m.isAbstract() || !m.getName().equals(READ_INTO_FIELD) || m.getParamCount() != 2) {
                    continue;
                }
                IR ir = m.getIR();
                for (Stmt stmt : ir.getStmts()) {
                    if (stmt instanceof Invoke invoke && !invoke.isDynamic()
                            && invoke.getMethodRef().getDeclaringClass().getName()
                            .equals("java.lang.reflect.Field")
                            && invoke.getMethodRef().getName().equals("set")) {
                        if (invoke.getInvokeExp().getArg(0) != ir.getParam(1)) {
                            throw shape(m + ": " + invoke + " is not on the parameter target");
                        }
                        found.add(invoke);
                    }
                }
            }
        }
        if (found.size() != 1) {
            throw shape(found.size() + " Field.set sites in readIntoField of BoundField subclasses");
        }
        return found.get(0);
    }

    /**
     * Inside gson: {@code readIntoField} is called only in a
     * {@code readField} method, with its first parameter as the target.
     */
    private static void checkCallers(List<JClass> gson) throws StandDown {
        for (JClass c : gson) {
            for (JMethod m : c.getDeclaredMethods()) {
                if (m.isAbstract() || m.isNative()) {
                    continue;
                }
                IR ir = m.getIR();
                for (Stmt stmt : ir.getStmts()) {
                    if (stmt instanceof Invoke invoke && !invoke.isDynamic()
                            && invoke.getMethodRef().getName().equals(READ_INTO_FIELD)
                            && GsonModel.isGson(invoke.getMethodRef().getDeclaringClass())
                            && !(m.getName().equals(READ_FIELD) && m.getParamCount() == 3
                            && invoke.getInvokeExp() instanceof InvokeInstanceExp
                            && invoke.getInvokeExp().getArg(1) == ir.getParam(0))) {
                        throw shape(m + " calls " + invoke.getMethodRef());
                    }
                }
            }
        }
    }

    /**
     * No class implements {@code InstanceCreator}; no class outside gson
     * implements {@code ObjectConstructor} or extends {@code BoundField},
     * the reflective adapter or {@code UnsafeAllocator}.
     */
    private static void checkHierarchy(ClassHierarchy hierarchy) throws StandDown {
        // absent from the world (no class refers to it): nothing implements it
        JClass creator = hierarchy.getClass(INSTANCE_CREATOR);
        List<JClass> gsonTypes = new ArrayList<>();
        for (String name : List.of(OBJECT_CONSTRUCTOR, BOUND_FIELD, ADAPTER, UNSAFE_ALLOCATOR)) {
            gsonTypes.add(gsonClass(hierarchy, name));
        }
        for (JClass c : hierarchy.allClasses().toList()) {
            if (creator != null && c != creator && hierarchy.isSubclass(creator, c)) {
                throw new StandDown("SD-CREATOR", c + " implements " + INSTANCE_CREATOR);
            }
            if (GsonModel.isGson(c)) {
                continue;
            }
            for (JClass t : gsonTypes) {
                if (hierarchy.isSubclass(t, c)) {
                    throw new StandDown("SD-SUBTYPE", c + " is a subtype of " + t);
                }
            }
        }
    }

    /**
     * Outside gson: no method reference or method handle constant names a
     * gson method of the chain, no string constant is one of
     * {@link #CHAIN_STRINGS} or the name of {@code InstanceCreator} or
     * {@code ObjectConstructor}, and no Class, NameAndType or MethodType
     * constant refers to either type (a lambda or proxy implementing one).
     */
    private static void checkWorld(ClassHierarchy hierarchy) throws StandDown {
        String[] found = new String[1];
        for (JClass c : hierarchy.allClasses().toList()) {
            if (GsonModel.isGson(c)) {
                continue;
            }
            ConstantScan.scan(c, new ConstantScan.Visitor() {
                @Override
                public void methodRef(String owner, String name, String desc) {
                    check(owner, name, "a method reference of ");
                }

                @Override
                public void methodHandle(String owner, String name, String desc) {
                    check(owner, name, "a method handle constant of ");
                }

                @Override
                public void string(String value) {
                    if (found[0] == null && (CHAIN_STRINGS.contains(value)
                            || value.equals(INSTANCE_CREATOR) || value.equals(OBJECT_CONSTRUCTOR))) {
                        found[0] = c + " has the string constant " + value;
                    }
                }

                @Override
                public void typeText(String text) {
                    if (found[0] == null && (text.contains(CREATOR_TEXT)
                            || text.contains(CONSTRUCTOR_TEXT))) {
                        found[0] = c + " refers to an object constructor type in " + text;
                    }
                }

                private void check(String owner, String name, String what) {
                    if (found[0] == null && CHAIN.contains(name)
                            && owner.replace('/', '.').startsWith(GsonModel.PREFIX)) {
                        found[0] = c + " has " + what + owner + "#" + name;
                    }
                }
            });
            if (found[0] != null) {
                throw new StandDown("SD-CHAIN", found[0]);
            }
        }
    }

    private static StandDown shape(String detail) {
        return new StandDown("SD1", "the IR shape differs from the pinned gson: " + detail);
    }

    /**
     * @return whether the call is the {@code Field.set} of
     * {@code readIntoField}
     */
    public boolean isSite(Invoke invoke) {
        return invoke == site;
    }

    /**
     * @return the base objects of the site that gson can have made for a
     * read: of a kept type, of a type without a class file, or a
     * {@code Collection} or {@code Map}
     *
     * @param refused gets the others
     */
    public List<CSObj> admitted(Iterable<CSObj> bases, Consumer<CSObj> refused) {
        List<CSObj> out = new ArrayList<>();
        for (CSObj base : bases) {
            if (admits(base.getObject().getType())) {
                out.add(base);
            } else {
                refused.accept(base);
            }
        }
        return out;
    }

    boolean admits(Type type) {
        return keep.contains(type) || !GsonReadClosure.isFullyKnown(type)
                || typeSystem.isSubtype(collection, type) || typeSystem.isSubtype(map, type);
    }

    /**
     * @return the site
     */
    Invoke site() {
        return site;
    }
}
