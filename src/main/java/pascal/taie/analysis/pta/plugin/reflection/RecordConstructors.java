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

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.ExceptionEntry;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.ir.stmt.Throw;
import pascal.taie.ir.stmt.Unary;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

/**
 * {@code getDeclaredConstructor} and {@code getConstructor} of a class whose
 * record components the same method looked up first (option
 * {@code reflection-record-constructors}), the shape of Gson's
 * {@code ReflectionHelper$RecordSupportedHelper#getCanonicalRecordConstructor}:
 * <pre>
 * Object[] components = (Object[]) m.invoke(c);  // m: Class.getRecordComponents
 * ... components.length ...                     // before every path to the lookup
 * return c.getDeclaredConstructor(types);
 * </pre>
 * {@code Class.getRecordComponents} returns {@code null} for a class that is
 * not a record (its specification), so the array length throws a
 * {@code NullPointerException} for such a class, and the lookup is reached only
 * with a record class. The lookup then gives the constructors of the record
 * classes among its class objects only. No premise: the rule rests on the
 * JDK's specification and on the bytecode, read here:
 * <ul>
 *   <li>the class variable {@code c} of the lookup is a parameter of the method
 *       that the method never assigns;</li>
 *   <li>a {@code Method.invoke} call with {@code c} as its receiver argument
 *       has a result that is, directly or through casts, the base of an array
 *       length;</li>
 *   <li>every path from the method's entry, and from every exception handler,
 *       to the lookup passes that array length, and no handler that catches a
 *       {@code NullPointerException} covers it;</li>
 *   <li>in the lookup's context, the {@code Method} variable of the call holds
 *       only the {@code Method} object of {@code Class.getRecordComponents}.
 *       When it holds any other object, the class objects held back at the
 *       lookup in that context are given back, at the end of a phase, and the
 *       lookup keeps every class from then on.</li>
 * </ul>
 * A lookup of another shape keeps every class.
 */
final class RecordConstructors {

    private static final Logger logger = LogManager.getLogger(RecordConstructors.class);

    private static final String GET_RECORD_COMPONENTS =
            "<java.lang.Class: java.lang.reflect.RecordComponent[] getRecordComponents()>";

    private static final String METHOD = "java.lang.reflect.Method";

    /**
     * {@code NullPointerException} and its superclasses.
     */
    private static final Set<String> NULL_POINTER_CATCHERS = Set.of("java.lang.NullPointerException",
            "java.lang.RuntimeException", ClassNames.EXCEPTION, ClassNames.THROWABLE);

    private static final String RECORD = "java.lang.Record";

    /**
     * A lookup in a context.
     */
    private record Key(Context context, Invoke lookup) {
    }

    private final Solver solver;

    private final CSManager csManager;

    private final JMethod getRecordComponents;

    /**
     * The {@code Method} variable of each lookup of the guarded shape, empty
     * for a lookup of another shape.
     */
    private final Map<Invoke, Optional<Var>> guards = Maps.newMap();

    /**
     * The lookups whose class objects are held back in a context, with the
     * replay of each held class.
     */
    private final Map<Key, Map<JClass, Runnable>> held = Maps.newLinkedHashMap();

    private final Set<Key> released = new HashSet<>();

    private RecordConstructors(Solver solver, JMethod getRecordComponents) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.getRecordComponents = getRecordComponents;
    }

    /**
     * @return the rule, or {@code null} when the JDK has no
     * {@code Class.getRecordComponents} (logged)
     */
    static @Nullable RecordConstructors of(Solver solver) {
        ClassHierarchy hierarchy = solver.getHierarchy();
        JMethod method = hierarchy.getMethod(GET_RECORD_COMPONENTS);
        if (method == null) {
            logger.info("Record constructors: off, no {}", GET_RECORD_COMPONENTS);
            return null;
        }
        logger.info("Record constructors: on");
        return new RecordConstructors(solver, method);
    }

    /**
     * @return whether the lookup {@code lookup} in {@code context} gives the
     * constructors of {@code clazz} now; if not, {@code replay} runs when the
     * lookup is given back its classes
     */
    boolean admits(Context context, Invoke lookup, JClass clazz, Runnable replay) {
        Var method = guards.computeIfAbsent(lookup, RecordConstructors::guardOf).orElse(null);
        if (method == null || isRecord(clazz)) {
            return true;
        }
        Key key = new Key(context, lookup);
        if (released.contains(key)) {
            return true;
        }
        if (!holdsOnlyGetRecordComponents(context, method)) {
            release(key);
            return true;
        }
        held.computeIfAbsent(key, k -> Maps.newLinkedHashMap()).put(clazz, replay);
        return false;
    }

    /**
     * Gives the held classes back to each lookup and context whose
     * {@code Method} variable now holds another object than
     * {@code Class.getRecordComponents}.
     */
    void onPhaseFinish() {
        for (Key key : List.copyOf(held.keySet())) {
            Var method = guards.get(key.lookup()).orElseThrow();
            if (!holdsOnlyGetRecordComponents(key.context(), method)) {
                release(key);
            }
        }
    }

    /**
     * Tells {@code leftOut} the classes that are held back in the end.
     */
    void tell(LeftOut leftOut) {
        held.forEach((key, classes) -> classes.keySet().forEach(clazz ->
                leftOut.add("reflection-record-constructors", key.lookup(), clazz)));
    }

    private void release(Key key) {
        released.add(key);
        Map<JClass, Runnable> back = held.remove(key);
        if (back != null) {
            logger.info("Record constructors: {} classes back to {} in context {}",
                    back.size(), key.lookup(), key.context());
            back.values().forEach(Runnable::run);
        }
    }

    private boolean holdsOnlyGetRecordComponents(Context context, Var method) {
        PointsToSet pts = solver.getPointsToSetOf(csManager.getCSVar(context, method));
        if (pts == null) {
            return true;
        }
        for (CSObj obj : pts) {
            if (obj.getObject().getAllocation() != getRecordComponents) {
                return false;
            }
        }
        return true;
    }

    private static boolean isRecord(JClass clazz) {
        JClass superClass = clazz.getSuperClass();
        return superClass != null && superClass.getName().equals(RECORD);
    }

    /**
     * @return the {@code Method} variable whose call guards {@code lookup},
     * or empty when the lookup has another shape
     */
    private static Optional<Var> guardOf(Invoke lookup) {
        if (!(lookup.getInvokeExp() instanceof InvokeInstanceExp lookupExp)) {
            return Optional.empty();
        }
        Var clazz = lookupExp.getBase();
        JMethod container = lookup.getContainer();
        IR ir = container.getIR();
        if (!ir.getParams().contains(clazz) || isAssigned(ir, clazz)) {
            return Optional.empty();
        }
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof Invoke call && isMethodInvoke(call.getInvokeExp())
                    && call.getInvokeExp().getArg(0).equals(clazz) && call.getResult() != null) {
                Unary length = lengthOf(ir, call.getResult());
                if (length != null && guards(ir, length, lookup)) {
                    return Optional.of(((InvokeInstanceExp) call.getInvokeExp()).getBase());
                }
            }
        }
        return Optional.empty();
    }

    private static boolean isMethodInvoke(InvokeExp exp) {
        return exp instanceof InvokeInstanceExp && exp.getArgCount() == 2
                && exp.getMethodRef().getName().equals("invoke")
                && exp.getMethodRef().getDeclaringClass().getName().equals(METHOD);
    }

    private static boolean isAssigned(IR ir, Var var) {
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof DefinitionStmt<?, ?> def && var.equals(def.getLValue())) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return an array length whose base is {@code result} or, through
     * casts, a variable defined only from it, or {@code null}; also
     * {@code null} when another statement defines {@code result} too (the
     * IR is not SSA, so the length could read that value)
     */
    private static @Nullable Unary lengthOf(IR ir, Var result) {
        if (definitions(ir, result) != 1) {
            return null;
        }
        Set<Var> values = new HashSet<>();
        values.add(result);
        boolean grown = true;
        while (grown) {
            grown = false;
            for (Stmt stmt : ir.getStmts()) {
                if (stmt instanceof Cast cast && values.contains(cast.getRValue().getValue())
                        && !values.contains(cast.getLValue()) && definitions(ir, cast.getLValue()) == 1) {
                    values.add(cast.getLValue());
                    grown = true;
                }
            }
        }
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof Unary unary && unary.getRValue() instanceof ArrayLengthExp length
                    && values.contains(length.getBase())) {
                return unary;
            }
        }
        return null;
    }

    private static int definitions(IR ir, Var var) {
        int count = 0;
        for (Stmt stmt : ir.getStmts()) {
            if (stmt instanceof DefinitionStmt<?, ?> def && var.equals(def.getLValue())) {
                count++;
            }
        }
        return count;
    }

    /**
     * @return whether every path from the entry and from every exception
     * handler to {@code lookup} passes {@code length}, and no handler that
     * catches a {@code NullPointerException} covers {@code length}
     */
    private static boolean guards(IR ir, Unary length, Invoke lookup) {
        for (ExceptionEntry entry : ir.getExceptionEntries()) {
            if (covers(entry, length) && catchesNullPointer(entry)) {
                return false;
            }
        }
        Deque<Stmt> work = new ArrayDeque<>();
        Set<Stmt> seen = new HashSet<>();
        work.add(ir.getStmt(0));
        for (ExceptionEntry entry : ir.getExceptionEntries()) {
            work.add(entry.handler());
        }
        while (!work.isEmpty()) {
            Stmt stmt = work.poll();
            if (stmt == length || !seen.add(stmt)) {
                continue;
            }
            if (stmt == lookup) {
                return false;
            }
            work.addAll(successors(ir, stmt));
        }
        return true;
    }

    private static boolean covers(ExceptionEntry entry, Stmt stmt) {
        return entry.start().getIndex() <= stmt.getIndex() && stmt.getIndex() < entry.end().getIndex();
    }

    /**
     * @return whether the handler catches a {@code NullPointerException}: its
     * catch type is that class or one of its superclasses (or it catches all)
     */
    private static boolean catchesNullPointer(ExceptionEntry entry) {
        if (entry.catchType() == null) {
            return true;
        }
        return NULL_POINTER_CATCHERS.contains(entry.catchType().getName());
    }

    private static List<Stmt> successors(IR ir, Stmt stmt) {
        List<Stmt> next = new ArrayList<>();
        if (stmt instanceof Goto jump) {
            next.add(jump.getTarget());
        } else if (stmt instanceof If test) {
            next.add(test.getTarget());
            next.add(ir.getStmt(stmt.getIndex() + 1));
        } else if (stmt instanceof SwitchStmt choice) {
            next.addAll(choice.getTargets());
            next.add(choice.getDefaultTarget());
        } else if (!(stmt instanceof Return) && !(stmt instanceof Throw)
                && stmt.getIndex() + 1 < ir.getStmts().size()) {
            next.add(ir.getStmt(stmt.getIndex() + 1));
        }
        return next;
    }
}
