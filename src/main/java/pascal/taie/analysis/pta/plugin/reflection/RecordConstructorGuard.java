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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.ir.stmt.Unary;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.MethodNames;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * Option {@code reflection-record-guard} (px/s116-R1): the receiver
 * classes a canonical record constructor lookup can take.
 * <p>
 * The shape, as gson's {@code RecordSupportedHelper
 * .getCanonicalRecordConstructor(Class raw)} has it:
 * <pre>
 *   Object[] comps = (Object[]) getRecordComponents.invoke(raw); // or raw.getRecordComponents()
 *   Class[] types = new Class[comps.length];
 *   ...
 *   return raw.getDeclaredConstructor(types);
 * </pre>
 * {@code Class.getRecordComponents()} returns {@code null} for every class
 * that is not a record, and {@code comps.length} then throws before the
 * lookup runs. So when the receiver {@code raw} is a parameter (or
 * {@code this}) that the method never assigns, the length of the
 * argument array comes from {@code arraylength} of the result of
 * {@code getRecordComponents} on that same receiver, the lookup runs only
 * for a record class. A class whose direct superclass is not
 * {@code java.lang.Record} is not a record ({@code Class.isRecord()} needs
 * that superclass), and its constructors cannot be returned there; a
 * phantom class, or one whose superclass is unknown, may be a record.
 * <p>
 * For the reflective form the Method object must be
 * {@code Class#getRecordComponents} by its definitions, not by the
 * points-to set (an unresolved Method has no object at all): the Method
 * variable is defined only by {@code Class.get[Declared]Method} on the
 * constant {@code java.lang.Class} with the constant name
 * {@code "getRecordComponents"} (Class has one method of that name and
 * Object none), or only by a load of a private final field of which every
 * store, all in an initializer of its class, stores such a lookup's
 * result. A Method.invoke or lookup with a reflection log entry is not
 * guarded. As a write through Field.set can still reach an instance final
 * field, a class is held back, not dropped: as soon as a Method object
 * other than Class#getRecordComponents reaches the {@code Method.invoke}
 * (points-to sets only grow), every class held back at the lookups it
 * feeds, in that context, is resolved as without this option.
 * <p>
 * Each step is matched on the only definition of its variable; a variable
 * with more than one definition (or a phi) leaves the lookup unguarded.
 */
public final class RecordConstructorGuard extends AnalysisModelPlugin {

    /** Resolves receiver class objects at a constructor lookup as without the guard. */
    @FunctionalInterface
    interface Resolver {
        void resolve(Context context, Invoke lookup, List<CSObj> classObjs);
    }

    private static final String GET_RECORD_COMPONENTS =
            "<java.lang.Class: java.lang.reflect.RecordComponent[] getRecordComponents()>";

    private static final String METHOD_INVOKE =
            "<java.lang.reflect.Method: java.lang.Object invoke(java.lang.Object,java.lang.Object[])>";

    private static final String RECORD = "java.lang.Record";

    private static final String OBJECT = "java.lang.Object";

    /** The copies and casts {@link #onlyValueDef} follows. */
    private static final int MAX_COPIES = 16;

    private static final String CLASS = "java.lang.Class";

    private static final String GET_RECORD_COMPONENTS_NAME = "getRecordComponents";

    private static final Set<String> METHOD_LOOKUPS = Set.of(
            "<java.lang.Class: java.lang.reflect.Method getMethod(java.lang.String,java.lang.Class[])>",
            "<java.lang.Class: java.lang.reflect.Method getDeclaredMethod(java.lang.String,java.lang.Class[])>");

    /**
     * The source of the argument array length of a lookup: the call of
     * getRecordComponents, reflective when it is a {@code Method.invoke}.
     */
    private record Source(Invoke components, boolean reflective) {
    }

    /** The guarded lookups of a method, by the call that feeds them. */
    private final Map<JMethod, Map<Invoke, List<Invoke>>> lookupsBySource = Maps.newMap();

    /** The source of each guarded lookup; absent when the lookup is unguarded. */
    private final Map<Invoke, Optional<Source>> sources = Maps.newMap();

    /** The state of each reflective source in its context. */
    private final Map<CSCallSite, SourceState> states = Maps.newMap();

    private final Resolver resolver;

    private static final class SourceState {

        /** Whether a Method object other than Class#getRecordComponents arrived. */
        private boolean broken;

        /** The class objects held back, by lookup. */
        private final Map<Invoke, List<CSObj>> heldBack = Maps.newLinkedHashMap();
    }

    private final Set<Invoke> invokesWithLog;

    RecordConstructorGuard(Solver solver, Resolver resolver, Set<Invoke> invokesWithLog) {
        super(solver);
        this.resolver = resolver;
        this.invokesWithLog = invokesWithLog;
    }

    /**
     * @return the class objects among {@code classObjs} that the lookup
     * {@code lookup} (Class.getConstructor or getDeclaredConstructor) may
     * take now; the others are held back until the premise fails.
     */
    Iterable<CSObj> admit(Context context, Invoke lookup, PointsToSet classObjs) {
        Source source = source(lookup).orElse(null);
        SourceState state = source == null || !source.reflective() ? null
                : state(context, source.components());
        if (source == null || (state != null && state.broken)) {
            return classObjs;
        }
        List<CSObj> admitted = new ArrayList<>();
        for (CSObj obj : classObjs) {
            JClass clazz = CSObjs.toClass(obj);
            if (clazz == null || mayBeRecord(clazz)) {
                admitted.add(obj);
            } else if (state != null) {
                state.heldBack.computeIfAbsent(lookup, k -> new ArrayList<>()).add(obj);
            }
            // direct getRecordComponents(): a non-record never reaches the lookup
        }
        return admitted;
    }

    /**
     * A Method object at a {@code Method.invoke} that feeds a guarded
     * lookup: any object other than Class#getRecordComponents breaks the
     * premise and releases the classes held back in this context.
     */
    @InvokeHandler(signature = METHOD_INVOKE, argIndexes = {BASE})
    public void methodInvoke(Context context, Invoke invoke, PointsToSet methodObjs) {
        if (!lookupsBySource(invoke.getContainer()).containsKey(invoke)) {
            return;
        }
        SourceState state = state(context, invoke);
        if (state.broken) {
            return;
        }
        for (CSObj obj : methodObjs) {
            if (!(obj.getObject().getAllocation() instanceof JMethod method
                    && method.getSignature().equals(GET_RECORD_COMPONENTS))) {
                state.broken = true;
                state.heldBack.forEach((lookup, objs) -> resolver.resolve(context, lookup, objs));
                state.heldBack.clear();
                return;
            }
        }
    }

    private SourceState state(Context context, Invoke components) {
        return states.computeIfAbsent(csManager.getCSCallSite(context, components),
                k -> new SourceState());
    }

    /**
     * {@code true} unless {@code clazz} cannot be a record: Class.isRecord()
     * needs java.lang.Record as the direct superclass.
     */
    private static boolean mayBeRecord(JClass clazz) {
        if (clazz.isPhantom()) {
            return true;
        }
        JClass superClass = clazz.getSuperClass();
        if (superClass == null) {
            return !clazz.isInterface() && !clazz.getName().equals(OBJECT);
        }
        return superClass.getName().equals(RECORD);
    }

    private Optional<Source> source(Invoke lookup) {
        lookupsBySource(lookup.getContainer());
        return sources.getOrDefault(lookup, Optional.empty());
    }

    private Map<Invoke, List<Invoke>> lookupsBySource(JMethod container) {
        return lookupsBySource.computeIfAbsent(container, method -> {
            Map<Invoke, List<Invoke>> bySource = Maps.newMap();
            IR ir = method.getIR();
            ir.invokes(false).filter(RecordConstructorGuard::isConstructorLookup).forEach(lookup -> {
                Optional<Source> source = findSource(ir, lookup);
                sources.put(lookup, source);
                source.ifPresent(s -> bySource
                        .computeIfAbsent(s.components(), k -> new ArrayList<>()).add(lookup));
            });
            return bySource;
        });
    }

    private static boolean isConstructorLookup(Invoke invoke) {
        String sig = invoke.getMethodRef().toString();
        return sig.equals("<java.lang.Class: java.lang.reflect.Constructor getConstructor(java.lang.Class[])>")
                || sig.equals("<java.lang.Class: java.lang.reflect.Constructor getDeclaredConstructor(java.lang.Class[])>");
    }

    /**
     * Matches the shape on the only definition of each variable (see the
     * class comment).
     */
    private Optional<Source> findSource(IR ir, Invoke lookup) {
        if (invokesWithLog.contains(lookup)) {
            return Optional.empty();
        }
        Var receiver = lookup.getInvokeExp() instanceof InvokeInstanceExp exp
                ? exp.getBase() : null;
        if (receiver == null || lookup.getInvokeExp().getArgCount() != 1
                || !(ir.isParam(receiver) || receiver.equals(ir.getThis()))
                || ir.stmts().anyMatch(s -> definesVar(s, receiver))) {
            return Optional.empty();
        }
        if (!(onlyDef(ir, lookup.getInvokeExp().getArg(0)) instanceof New newArray
                && newArray.getRValue() instanceof NewArray array)
                || !(onlyDef(ir, array.getLength()) instanceof Unary unary
                && unary.getRValue() instanceof ArrayLengthExp length)) {
            return Optional.empty();
        }
        if (!(onlyValueDef(ir, length.getBase()) instanceof Invoke call)) {
            return Optional.empty();
        }
        String sig = call.getMethodRef().toString();
        if (sig.equals(GET_RECORD_COMPONENTS)
                && call.getInvokeExp() instanceof InvokeInstanceExp exp
                && exp.getBase().equals(receiver)) {
            return Optional.of(new Source(call, false));
        }
        if (sig.equals(METHOD_INVOKE) && !invokesWithLog.contains(call)
                && call.getInvokeExp().getArg(0).equals(receiver)
                && call.getInvokeExp() instanceof InvokeInstanceExp exp
                && isRecordComponentsMethod(ir, exp.getBase())) {
            return Optional.of(new Source(call, true));
        }
        return Optional.empty();
    }

    /**
     * @return whether the definitions of {@code methodVar} make every value
     * it holds Class#getRecordComponents (see the class comment)
     */
    private boolean isRecordComponentsMethod(IR ir, Var methodVar) {
        Stmt def = onlyValueDef(ir, methodVar);
        if (def instanceof Invoke lookup) {
            return isRecordComponentsLookup(lookup);
        }
        if (!(def instanceof LoadField load)) {
            return false;
        }
        JField field = load.getFieldRef().resolveNullable();
        if (field == null || !field.isPrivate() || !field.isFinal()) {
            return false;
        }
        String initializer = field.isStatic() ? MethodNames.CLINIT : MethodNames.INIT;
        for (JMethod method : field.getDeclaringClass().getDeclaredMethods()) {
            if (method.isAbstract() || method.isNative()) {
                continue;
            }
            IR methodIR = method.getIR();
            for (Stmt stmt : methodIR) {
                if (stmt instanceof StoreField store
                        && field.equals(store.getFieldRef().resolveNullable())
                        && (!method.getName().equals(initializer)
                        || !(onlyValueDef(methodIR, store.getRValue()) instanceof Invoke lookup
                        && isRecordComponentsLookup(lookup)))) {
                    return false;
                }
            }
        }
        return true;
    }

    /**
     * @return whether {@code lookup} is Class.get[Declared]Method on the
     * constant java.lang.Class with the constant name getRecordComponents
     * and no reflection log entry
     */
    private boolean isRecordComponentsLookup(Invoke lookup) {
        if (!METHOD_LOOKUPS.contains(lookup.getMethodRef().toString())
                || invokesWithLog.contains(lookup)
                || !(lookup.getInvokeExp() instanceof InvokeInstanceExp exp)) {
            return false;
        }
        Var base = exp.getBase();
        Var name = exp.getArg(0);
        return base.isConst() && base.getConstValue() instanceof ClassLiteral cls
                && cls.getTypeValue() instanceof ClassType type
                && type.getName().equals(CLASS)
                && name.isConst() && name.getConstValue() instanceof StringLiteral str
                && str.getString().equals(GET_RECORD_COMPONENTS_NAME);
    }

    /**
     * @return the only definition of {@code var} after copies and casts
     * (at most {@link #MAX_COPIES} of them), or {@code null}
     */
    private static @Nullable Stmt onlyValueDef(IR ir, Var var) {
        Stmt def = onlyDef(ir, var);
        for (int i = 0; i < MAX_COPIES && (def instanceof Copy || def instanceof Cast); i++) {
            Var from = def instanceof Copy copy ? copy.getRValue()
                    : ((Cast) def).getRValue().getValue();
            def = onlyDef(ir, from);
        }
        return def instanceof Copy || def instanceof Cast ? null : def;
    }

    private static boolean definesVar(Stmt stmt, Var var) {
        return stmt.getDef().filter(var::equals).isPresent();
    }

    /**
     * @return the only statement that defines {@code var}, or {@code null}.
     */
    private static @Nullable Stmt onlyDef(IR ir, Var var) {
        List<Stmt> defs = ir.stmts().filter(s -> definesVar(s, var)).limit(2).toList();
        return defs.size() == 1 ? defs.get(0) : null;
    }
}
