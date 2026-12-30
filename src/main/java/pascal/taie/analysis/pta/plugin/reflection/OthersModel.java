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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.annotation.Annotation;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.language.type.VoidType;

import java.util.ArrayList;
import java.util.List;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * Models other non-core reflection APIs.
 */
public class OthersModel extends AnalysisModelPlugin {

    private static final Descriptor PARAM_ANNOTATIONS = () -> "ParamAnnotations";

    private final MetaObjHelper helper;

    /**
     * {@code java.lang.Object}.
     */
    private final JClass objectClass;

    /**
     * Annotation[].
     */
    private final ArrayType annotation1Array;

    /**
     * Annotation[][].
     */
    private final ArrayType annotation2Array;

    /**
     * Option {@code reflection-annotation-index}: {@link #getAnnotation}
     * answers through an {@link AnnotationLookup} (the same calls in the
     * same order, without the product of the two sets).
     */
    private final boolean annotationIndex;

    /**
     * Whether annotations are objects of their interface; false with option
     * {@code reflection-annotations}, where {@link AnnotationProxyModel}
     * gives them.
     */
    private final boolean bareAnnotations;

    /**
     * The hold of option {@code reflection-getters-model-return}, told
     * every class constant {@link #getClass} gives, or {@code null} when the
     * option is off.
     */
    private final @Nullable GetterReturnHold returnHold;

    /**
     * The {@code getClass} calls answered on arrays.
     */
    private final ArrayCopyClassSites arrayCopies = new ArrayCopyClassSites();

    /**
     * The merge of option {@code reflective-array-merge}, told the typed
     * copies of its merged objects, or {@code null} when it is off.
     */
    private final @Nullable ReflectiveArrayMerge arrayMerge;

    /**
     * The calls that this model does not answer, or {@code null} when they
     * are not kept.
     */
    private final @Nullable UnresolvedReflection unresolved;

    /**
     * Answers the {@code getClass} calls that this model leaves without a
     * class, or {@code null} when option {@code reflection-get-class-uses}
     * is off.
     */
    private final @Nullable ClassesByUse byUse;

    public OthersModel(Solver solver, MetaObjHelper helper) {
        this(solver, helper, null, null, null, null, true);
    }

    OthersModel(Solver solver, MetaObjHelper helper, @Nullable GetterReturnHold returnHold,
                @Nullable ReflectiveArrayMerge arrayMerge,
                @Nullable UnresolvedReflection unresolved, @Nullable ClassesByUse byUse,
                boolean bareAnnotations) {
        super(solver);
        this.bareAnnotations = bareAnnotations;
        this.helper = helper;
        this.returnHold = returnHold;
        this.arrayMerge = arrayMerge;
        this.unresolved = unresolved;
        this.byUse = byUse;
        annotationIndex = solver.getOptions().getBoolean("reflection-annotation-index");
        ClassType annotationType = typeSystem.getClassType(ClassNames.ANNOTATION);
        objectClass = hierarchy.getJREClass(ClassNames.OBJECT);
        annotation1Array = typeSystem.getArrayType(annotationType, 1);
        annotation2Array = typeSystem.getArrayType(annotationType, 2);
    }

    // ---------- Model for java.lang.Object starts ----------

    /**
     * Gives the class of the type by which each receiver is known. No object
     * has an interface as its class: one that is known by an interface (a
     * lambda, a method reference, an annotation) has a class made at run
     * time, whose public methods are those of the interface and those of
     * {@code Object}. The two class objects together stand for it. Not
     * modelled: its own name, and that its superclass is not the one of the
     * interface.
     * <p>
     * {@link GetterReturnHold} is told of the interface only: {@code Object}
     * is never handed on without it.
     */
    @InvokeHandler(signature = "<java.lang.Object: java.lang.Class getClass()>", argIndexes = {BASE})
    public void getClass(Context context, Invoke invoke, PointsToSet recvObjs) {
        Var result = invoke.getResult();
        if (result == null) {
            return;
        }
        if (invoke.getContainer().isApplication()) {
            boolean arrays = false;
            for (CSObj recv : recvObjs) {
                Type type = recv.getObject().getType();
                if (type instanceof ClassType classType) {
                    Obj classObj = helper.getMetaObj(classType.getJClass());
                    if (returnHold != null) {
                        returnHold.gotClass(recv.getObject(), classType.getJClass());
                    }
                    solver.addVarPointsTo(context, result, classObj);
                    if (classType.getJClass().isInterface()) {
                        solver.addVarPointsTo(context, result, helper.getMetaObj(objectClass));
                    }
                } else if (type instanceof ArrayType) {
                    arrays = true;
                }
            }
            if (arrays) {
                addTypedCopyClasses(context, invoke, result, recvObjs);
                addNeededClasses(context, invoke, result, recvObjs);
            }
        } else {
            if (hasArrayReceiver(recvObjs)) {
                // library code: only arrays at typed-copy sites are answered;
                // the class of a non-array object stays with addNeededClasses
                addTypedCopyClasses(context, invoke, result, recvObjs);
            }
            addNeededClasses(context, invoke, result, recvObjs);
        }
    }

    private void addNeededClasses(Context context, Invoke invoke, Var result,
                                  PointsToSet recvObjs) {
        if (byUse != null && !recvObjs.isEmpty()) {
            byUse.getClass(context, invoke, result, recvObjs, arrayCopies.makesTypedCopy(invoke));
        }
    }

    /**
     * Answers {@code getClass} on the arrays of {@code recvObjs} where the
     * class object only makes a typed copy of an array (toArray(T[]),
     * s119 fx48), in application and library code alike. Elsewhere an
     * array's class stays unanswered, as before fx48. A typed copy makes
     * only arrays of the receiver's own type, so this never makes a new
     * array type; answering every application array did (s120 fx51: the
     * medium solve kept making ever deeper array types and never reached
     * its fixed point). The site is decided only once an array receiver
     * arrives. A merged array object of option {@code reflective-array-merge}
     * gives the array types of its members instead of its own
     * {@code Object[]}: the types of the arrays it stands for, which were
     * made already, so no new array type either.
     */
    private void addTypedCopyClasses(Context context, Invoke invoke, Var result,
                                     PointsToSet recvObjs) {
        if (!arrayCopies.makesTypedCopy(invoke)) {
            return;
        }
        for (CSObj recv : recvObjs) {
            Obj obj = recv.getObject();
            if (arrayMerge != null && MergedArrayObjs.isMerged(obj)) {
                // the array types of its members, not its own Object[]
                arrayMerge.onGetClass(context, result, obj);
            } else if (obj.getType() instanceof ArrayType type) {
                solver.addVarPointsTo(context, result, helper.getMetaObj(type));
            }
        }
    }

    private static boolean hasArrayReceiver(PointsToSet recvObjs) {
        for (CSObj recv : recvObjs) {
            if (recv.getObject().getType() instanceof ArrayType) {
                return true;
            }
        }
        return false;
    }
    // ---------- Model for java.lang.Object ends ----------

    // ---------- Model for java.lang.Class starts ----------
    /**
     * The JVM's answer to {@code int.class}, which reads the field
     * {@code Integer.TYPE}. A call with a text that names no primitive type,
     * or with an unknown one, is reported.
     */
    @InvokeHandler(signature = "<java.lang.Class: java.lang.Class getPrimitiveClass(java.lang.String)>", argIndexes = {0})
    public void getPrimitiveClass(Context context, Invoke invoke, PointsToSet nameObjs) {
        Var result = invoke.getResult();
        if (result != null) {
            nameObjs.forEach(nameObj -> {
                Type type = primitiveType(CSObjs.toString(nameObj));
                if (type != null) {
                    solver.addVarPointsTo(context, result,
                            heapModel.getConstantObj(ClassLiteral.get(type)));
                } else if (unresolved != null) {
                    unresolved.add(invoke);
                }
            });
        }
    }

    /**
     * @return the primitive type or {@code void} of that name, {@code null}
     * for any other text
     */
    static @Nullable Type primitiveType(@Nullable String name) {
        if (name == null) {
            return null;
        }
        TypeSystem types = World.get().getTypeSystem();
        return name.equals(VoidType.VOID.getName()) ? VoidType.VOID
                : types.isPrimitiveType(name) ? types.getPrimitiveType(name) : null;
    }

    @InvokeHandler(signature = "<java.lang.Class: java.lang.annotation.Annotation getAnnotation(java.lang.Class)>", argIndexes = {BASE, 0})
    public void getAnnotation(Context context, Invoke invoke,
                              PointsToSet baseClasses, PointsToSet annoClasses) {
        Var result = invoke.getResult();
        if (!bareAnnotations) {
            return;
        }
        if (result != null && annotationIndex) {
            AnnotationLookup lookup = new AnnotationLookup(annoClasses);
            baseClasses.forEach(baseClass -> {
                JClass baseClazz = CSObjs.toClass(baseClass);
                if (baseClazz != null) {
                    lookup.forEachAnswer(baseClazz, a -> solver.addVarPointsTo(
                            context, result, helper.getAnnotationObj(a)));
                }
            });
        } else if (result != null) {
            baseClasses.forEach(baseClass -> {
                JClass baseClazz = CSObjs.toClass(baseClass);
                if (baseClazz != null) {
                    annoClasses.forEach(annoClass -> {
                        JClass annoClazz = CSObjs.toClass(annoClass);
                        if (annoClazz != null) {
                            Annotation a = baseClazz.getAnnotation(annoClazz.getName());
                            if (a != null) {
                                Obj annoObj = helper.getAnnotationObj(a);
                                solver.addVarPointsTo(context, result, annoObj);
                            }
                        }
                    });
                }
            });
        }
    }
    // ---------- Model for java.lang.Class ends ----------

    // ---------- Model for java.lang.reflect.Method starts ----------
    @InvokeHandler(signature = "<java.lang.reflect.Method: java.lang.annotation.Annotation[][] getParameterAnnotations()>", argIndexes = {BASE})
    public void getParameterAnnotations(Context context, Invoke invoke, PointsToSet mtdObjs) {
        Var result = invoke.getResult();
        if (result != null && bareAnnotations) {
            mtdObjs.forEach(mtdObj -> MemberObjs.forEachMember(context, invoke, mtdObj, member -> {
                if (member instanceof JMethod method && !method.isConstructor()) {
                    List<Annotation> paramAnnos = new ArrayList<>();
                    for (int i = 0; i < method.getParamCount(); ++i) {
                        for (Annotation anno : method.getParamAnnotations(i)) {
                            if (helper.hasAnnotationClass(anno)) {
                                paramAnnos.add(anno);
                            }
                        }
                    }
                    if (!paramAnnos.isEmpty()) {
                        PointsToSet annoSet = solver.makePointsToSet();
                        paramAnnos.forEach(anno -> {
                            Obj annoObj = helper.getAnnotationObj(anno);
                            annoSet.addObject(csManager.getCSObj(emptyContext, annoObj));
                        });
                        // Annotation[*] anno1Array = annotation;
                        Obj anno1Array = heapModel.getMockObj(PARAM_ANNOTATIONS, invoke,
                                annotation1Array, invoke.getContainer());
                        CSObj csAnno1Array = csManager.getCSObj(context, anno1Array);
                        solver.addPointsTo(csManager.getArrayIndex(csAnno1Array), annoSet);
                        // Annotation[*][] anno2Array = anno1Array;
                        Obj anno2Array = heapModel.getMockObj(PARAM_ANNOTATIONS, invoke,
                                annotation2Array, invoke.getContainer());
                        CSObj csAnno2Array = csManager.getCSObj(context, anno2Array);
                        solver.addPointsTo(csManager.getArrayIndex(csAnno2Array), csAnno1Array);
                        // result = anno2Array;
                        solver.addVarPointsTo(context, result, anno2Array);
                    }
                }
            }));
        }
    }
    // ---------- Model for java.lang.reflect.Method ends ----------
}
