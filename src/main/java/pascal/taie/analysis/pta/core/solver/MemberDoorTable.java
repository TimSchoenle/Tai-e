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

package pascal.taie.analysis.pta.core.solver;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.element.StaticField;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.Collections;
import java.util.Comparator;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * The member-door table of the probe snapshot (option {@value #OPTION},
 * read only with {@code probe-snapshot}; a diagnostic, never on in normal
 * runs): for each mock object of type {@code Method}, {@code Field} or
 * {@code Constructor} (the reflection meta objects), the pointer of the
 * first direct add that gave it, kept in one identity map (one entry put
 * at that add). A meta object enters the pointer flow graph by a direct
 * add of the model that made it, so that pointer names its door: the
 * result variable of the getter invoke (a variable a model writes that is
 * not an invoke result is named as a variable), or the elements of an
 * array object allocated at a getter invoke (the member arrays of
 * {@code getMethods()} and the like). Every pointer that took a meta object
 * by a direct add is kept too (one identity-set entry). A meta object is
 * one per member, so the first door names only the getter that ran first;
 * the door pointers at the write name every getter that gives it. At the
 * write the doors are grouped by (door kind, caller, line, getter,
 * descriptor), with by kind: the meta objects each door gave first and of
 * these the ones in the largest points-to set of all pointers; the
 * distinct meta objects its door pointers hold at the write and of these
 * the ones in the largest set.
 * <p>
 * The solver calls in only when the option is on.
 */
final class MemberDoorTable {

    static final String OPTION = "probe-member-doors";

    static final String FILE = "member-doors.tsv";

    static final String HEADER = "door_kind\tcaller\tline\tgetter\tdescriptor"
            + "\tmethods\tfields\tconstructors"
            + "\tlargest_methods\tlargest_fields\tlargest_constructors"
            + "\tgives_methods\tgives_fields\tgives_constructors"
            + "\tgives_largest_methods\tgives_largest_fields\tgives_largest_constructors";

    /** The column offsets of the count groups, each {@link #KINDS} wide. */
    private static final int FIRST = 0;

    private static final int FIRST_LARGEST = 3;

    private static final int GIVES = 6;

    private static final int GIVES_LARGEST = 9;

    private static final int COLUMNS = 12;

    private static final int KINDS = 3;

    private static final String NONE = "-";

    /** The meta object types by kind: Method, Field, Constructor. */
    private final Type[] kindTypes;

    /** Per meta object, the pointer of its first direct add. */
    private final Map<Obj, Pointer> firstAdds = new IdentityHashMap<>();

    /** The pointers that took a meta object by a direct add. */
    private final Set<Pointer> doorPointers = Collections.newSetFromMap(new IdentityHashMap<>());

    private MemberDoorTable(Type[] kindTypes) {
        this.kindTypes = kindTypes;
    }

    /**
     * @return the table, null when {@code on} is false
     */
    static @Nullable MemberDoorTable of(boolean on, TypeSystem typeSystem) {
        if (!on) {
            return null;
        }
        return new MemberDoorTable(new Type[]{
                typeSystem.getClassType(ClassNames.METHOD),
                typeSystem.getClassType(ClassNames.FIELD),
                typeSystem.getClassType(ClassNames.CONSTRUCTOR)});
    }

    /** Forgets what an earlier solve recorded. */
    void reset() {
        firstAdds.clear();
        doorPointers.clear();
    }

    /** The objects {@code pts} are added to {@code target} directly. */
    void offerDirect(Pointer target, PointsToSet pts) {
        boolean door = false;
        for (CSObj csObj : pts) {
            Obj obj = csObj.getObject();
            if (isMeta(obj)) {
                firstAdds.putIfAbsent(obj, target);
                door = true;
            }
        }
        if (door) {
            doorPointers.add(target);
        }
    }

    private boolean isMeta(Obj obj) {
        return obj instanceof MockObj && kindOf(obj.getType()) >= 0;
    }

    private int kindOf(Type type) {
        for (int k = 0; k < KINDS; ++k) {
            if (kindTypes[k] == type) {
                return k;
            }
        }
        return -1;
    }

    /**
     * Writes {@value #FILE} into {@code dir}: one row per door, in
     * descending order of the meta objects it gives, then of those it gave
     * first (ties by text); the largest columns count the meta objects of
     * {@code largest} (the largest points-to set, null if there is none).
     * A file that exists already fails the write.
     */
    void write(Path dir, @Nullable Pointer largest) throws IOException {
        Map<Var, Invoke> definitions = new IdentityHashMap<>();
        Map<Pointer, String> doorOfPointer = new IdentityHashMap<>();
        Map<String, long[]> doors = Maps.newLinkedHashMap();
        BitSet inLargest = new BitSet();
        PointsToSet largestSet = largest == null ? null : largest.getPointsToSet();
        if (largestSet != null) {
            for (CSObj csObj : largestSet) {
                inLargest.set(csObj.getObject().getIndex());
            }
        }
        firstAdds.forEach((obj, pointer) -> {
            String door = doorOfPointer.computeIfAbsent(pointer, p -> doorText(p, definitions));
            long[] counts = doors.computeIfAbsent(key(door, obj), k -> new long[COLUMNS]);
            ++counts[FIRST + kindOf(obj.getType())];
            if (inLargest.get(obj.getIndex())) {
                ++counts[FIRST_LARGEST + kindOf(obj.getType())];
            }
        });
        // per door key, the meta objects its door pointers hold, by index
        Map<String, BitSet> given = Maps.newMap();
        for (Pointer pointer : doorPointers) {
            PointsToSet pts = pointer.getPointsToSet();
            if (pts == null) {
                continue;
            }
            String door = doorOfPointer.computeIfAbsent(pointer, p -> doorText(p, definitions));
            for (CSObj csObj : pts) {
                Obj obj = csObj.getObject();
                if (!isMeta(obj)) {
                    continue;
                }
                String key = key(door, obj);
                BitSet seen = given.computeIfAbsent(key, k -> new BitSet());
                if (!seen.get(obj.getIndex())) {
                    seen.set(obj.getIndex());
                    long[] counts = doors.computeIfAbsent(key, k -> new long[COLUMNS]);
                    ++counts[GIVES + kindOf(obj.getType())];
                    if (inLargest.get(obj.getIndex())) {
                        ++counts[GIVES_LARGEST + kindOf(obj.getType())];
                    }
                }
            }
        }
        List<Map.Entry<String, long[]>> rows = new ArrayList<>(doors.entrySet());
        rows.sort(Comparator.comparingLong((Map.Entry<String, long[]> e) -> -total(e.getValue(), GIVES))
                .thenComparingLong(e -> -total(e.getValue(), FIRST))
                .thenComparing(Map.Entry::getKey));
        try (Writer out = Files.newBufferedWriter(dir.resolve(FILE), StandardCharsets.UTF_8,
                StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
            out.write(HEADER + '\n');
            for (Map.Entry<String, long[]> row : rows) {
                StringBuilder line = new StringBuilder(row.getKey());
                for (long count : row.getValue()) {
                    line.append('\t').append(count);
                }
                out.write(line.append('\n').toString());
            }
        }
    }

    private static String key(String door, Obj obj) {
        return door + '\t' + FieldWriterTable.clean(((MockObj) obj).getDescriptor().string());
    }

    private static long total(long[] counts, int offset) {
        long total = 0;
        for (int k = 0; k < KINDS; ++k) {
            total += counts[offset + k];
        }
        return total;
    }

    /**
     * @return the door text of {@code pointer}: door kind, caller, line and
     * getter, separated by tabs
     */
    private static String doorText(Pointer pointer, Map<Var, Invoke> definitions) {
        if (pointer instanceof CSVar csVar) {
            Var var = csVar.getVar();
            Invoke invoke = definitions.computeIfAbsent(var, MemberDoorTable::definition);
            return invoke != null ? invokeText("invoke", invoke)
                    : row("var", var.getMethod().getSignature(), NONE, var.getName());
        } else if (pointer instanceof ArrayIndex array) {
            Obj obj = array.getArray().getObject();
            Object alloc = obj.getAllocation();
            if (alloc instanceof Invoke invoke) {
                return invokeText("array-of-invoke", invoke);
            } else if (obj instanceof NewObj newObj) {
                return row("array-new", newObj.getAllocation().getContainer().getSignature(),
                        Integer.toString(newObj.getAllocation().getLineNumber()), NONE);
            } else {
                return row("array", NONE, NONE, obj.toString());
            }
        } else if (pointer instanceof InstanceField field) {
            return row("instance-field", NONE, NONE, field.getField().getSignature());
        } else if (pointer instanceof StaticField field) {
            return row("static-field", NONE, NONE, field.getField().getSignature());
        } else if (pointer instanceof MockPointer mock) {
            return row("mock", NONE, NONE, mock.getDescriptor().description());
        } else {
            return row("other", NONE, NONE, pointer.toString());
        }
    }

    /**
     * @return the invoke of the method of {@code var} whose result is
     * {@code var}, or null
     */
    private static @Nullable Invoke definition(Var var) {
        for (Stmt stmt : var.getMethod().getIR()) {
            if (stmt instanceof Invoke invoke && invoke.getResult() == var) {
                return invoke;
            }
        }
        return null;
    }

    private static String invokeText(String kind, Invoke invoke) {
        return row(kind, invoke.getContainer().getSignature(),
                Integer.toString(invoke.getLineNumber()), getter(invoke));
    }

    /**
     * @return the declaring class and name of the method {@code invoke}
     * calls; for an invokedynamic (no method reference) its bootstrap
     * method's and the dynamic name
     */
    private static String getter(Invoke invoke) {
        if (invoke.getInvokeExp() instanceof InvokeDynamic dynamic) {
            return "invokedynamic " + dynamic.getBootstrapMethodRef().getDeclaringClass().getName()
                    + '.' + dynamic.getBootstrapMethodRef().getName() + ' ' + dynamic.getMethodName();
        }
        return invoke.getMethodRef().getDeclaringClass().getName() + '.'
                + invoke.getMethodRef().getName();
    }

    private static String row(String kind, String caller, String line, String getter) {
        return kind + '\t' + FieldWriterTable.clean(caller) + '\t' + line + '\t'
                + FieldWriterTable.clean(getter);
    }

    /**
     * @return the text of an allocation statement: its container, line and
     * (for an invoke) the getter
     */
    static String siteText(Stmt stmt) {
        if (stmt instanceof Invoke invoke) {
            return invoke.getContainer().getSignature() + " L" + invoke.getLineNumber()
                    + ' ' + getter(invoke);
        }
        return stmt + " L" + stmt.getLineNumber();
    }
}
