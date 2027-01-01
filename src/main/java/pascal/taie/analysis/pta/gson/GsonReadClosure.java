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
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.plugin.util.LibraryData;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.annotation.Annotation;
import pascal.taie.language.annotation.ClassElement;
import pascal.taie.language.annotation.Element;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code gson-read-closure} (owner premise S118-P7, read on gson
 * 2.13.2, 2.14.0 and 2.15.0: S120-P49, S124-P15): every class
 * the pinned gson makes by reflection or Unsafe (the construct bodies of
 * {@code ConstructorConstructor}, {@code RecordAdapter#finalize},
 * {@code ArrayTypeAdapter#read}) is a seed, a declared field type reachable
 * from one closed over superclasses (with the type arguments of the generic
 * superclass), or a {@code @JsonAdapter} value class. The keep set
 * ({@link KeepSet}) is computed once from the IR at the start of the solve;
 * the four construct sinks then make only kept classes:
 * <ul>
 * <li>S1: argument 0 of {@code UnsafeAllocator#newInstance(Class)} (an
 * argument filter, {@link KeepSetFilter});</li>
 * <li>S2, S3: {@code Constructor#newInstance} of a constructor of a kept
 * class ({@link #dropsConstructor});</li>
 * <li>S4: {@code Array#newInstance} of a kept array type
 * ({@link #dropsArray}).</li>
 * </ul>
 * Class objects of no fully known class pass everywhere. Any failed check
 * (SD1-SD5, a phantom class or an array of a type variable in the keep set)
 * stands the option down: the solve runs as without it. The checks go on
 * after a failure (except a failed pin or IR shape, after which the gson
 * model is not known) and the log lists every reason found, at most
 * {@value #MAX_LOG_LINES} lines.
 * SD2: the premise admits only entries from the client and authlib call
 * sites, so a call of a sink-reaching binding method counts only from a
 * class whose class path entry ({@link JClass#getOrigin()}) is one of the
 * jars of option {@code gson-entry-jars}.
 */
public final class GsonReadClosure {

    private static final Logger logger = LoggerFactory.getLogger(GsonReadClosure.class);

    public static final String OPTION = "gson-read-closure";

    private static final String JSON_ADAPTER = "com.google.gson.annotations.JsonAdapter";

    /**
     * The most lines one stand-down logs.
     */
    static final int MAX_LOG_LINES = 50;

    private final @Nullable StandDown standDown;

    /**
     * Every failed check, in the order found (empty when the option holds).
     */
    private final List<String> standDownReasons;

    private final Set<Type> keep;

    private final @Nullable Invoke unsafeSite;

    private final Set<Invoke> constructorSites;

    private final Set<Invoke> arraySites;

    private final TypeSystem typeSystem;

    private GsonReadClosure(@Nullable StandDown standDown, List<String> standDownReasons,
                            Set<Type> keep, @Nullable GsonModel model, TypeSystem typeSystem) {
        this.standDown = standDown;
        this.standDownReasons = standDownReasons;
        this.keep = keep;
        this.typeSystem = typeSystem;
        this.unsafeSite = model == null ? null : model.unsafeSite;
        this.constructorSites = model == null ? Set.of() : model.constructorSites;
        this.arraySites = model == null ? Set.of() : model.arraySites;
    }

    /**
     * Reads option {@code gson-entry-jars}: a '|'-separated list of the
     * paths of the client and authlib jars. The separator is '|' because
     * ';' separates the options of the Tai-e option string and ':' occurs in
     * Windows paths; '|' cannot occur in a Windows file name.
     *
     * @return the absolute, normalized paths (compared with
     * {@link JClass#getOrigin()} by {@link Path#equals}, so as the file
     * system compares names)
     * @throws ConfigException if the value is null, a part of the list is
     *                         empty or blank, or a path is invalid
     */
    public static Set<Path> parseEntryJars(@Nullable String value) {
        if (value == null) {
            throw new ConfigException("gson-read-closure needs gson-entry-jars"
                    + " (the client and authlib jars)");
        }
        Set<Path> jars = Sets.newSet();
        for (String part : value.split("\\|", -1)) {
            String path = part.strip();
            if (path.isEmpty()) {
                throw new ConfigException("gson-entry-jars: empty entry in '" + value + "'");
            }
            try {
                jars.add(Path.of(path).toAbsolutePath().normalize());
            } catch (InvalidPathException e) {
                throw new ConfigException("gson-entry-jars: invalid path " + path, e);
            }
        }
        return jars;
    }

    /**
     * Computes the keep set.
     *
     * @param entryJars the jars of option {@code gson-entry-jars}
     *                  ({@link #parseEntryJars})
     * @param pins      the result of SD1, taken before any IR of a gson
     *                  class was built ({@link #checkPins})
     */
    public static GsonReadClosure build(ClassHierarchy hierarchy, TypeSystem typeSystem,
                                        Set<Path> entryJars, PinCheck pins) {
        List<JClass> all = hierarchy.allClasses().toList();
        List<JClass> gson = all.stream().filter(GsonModel::isGson).toList();
        StandDowns failures = new StandDowns();
        GsonModel model = null;
        Set<Type> keep = Set.of();
        pins.failures.forEach(failures::add);
        if (failures.isEmpty()) {
            StandDown refused = pins.failure(OPTION);
            if (refused != null) {
                failures.add(refused);
            }
        }
        if (failures.isEmpty()) {
            try {
                model = new GsonModel(hierarchy, typeSystem, gson);
            } catch (StandDown e) {
                failures.add(e);
            }
        }
        if (model != null) {
            keep = new Analysis(hierarchy, typeSystem, all, gson, pins.release, model, entryJars,
                    failures).run();
        }
        if (model == null || !failures.isEmpty()) {
            List<String> reasons = failures.all().stream().map(StandDown::getMessage).toList();
            standDownLines(reasons).forEach(logger::info);
            return new GsonReadClosure(failures.all().get(0), reasons, Set.of(), null, typeSystem);
        }
        logger.info("gson-read-closure: {} kept types", keep.size());
        return new GsonReadClosure(null, List.of(), keep, model, typeSystem);
    }

    /**
     * @param reasons the failed checks, at least one
     * @return the log lines of a stand-down: a head line and one line per
     * reason, at most {@link #MAX_LOG_LINES} lines (the last one then says
     * how many reasons are left out).
     */
    static List<String> standDownLines(List<String> reasons) {
        List<String> lines = new ArrayList<>();
        lines.add("gson-read-closure stands down (option off for this solve): "
                + reasons.size() + " reason(s)");
        int room = MAX_LOG_LINES - 1;
        int shown = reasons.size() <= room ? reasons.size() : room - 1;
        for (int i = 0; i < shown; ++i) {
            lines.add("gson-read-closure stand-down reason " + (i + 1) + ": " + reasons.get(i));
        }
        if (shown < reasons.size()) {
            lines.add("gson-read-closure: " + (reasons.size() - shown)
                    + " more stand-down reason(s) not logged");
        }
        return lines;
    }

    /**
     * SD1: checks the class files of the loaded gson classes against the
     * pins of one release of gson. The frontend releases the class file of a
     * class once it builds the IR of the class, and another option builds the
     * IR of gson classes while the plugins are set up, before the solve starts
     * ({@code reflection-client-jars} at its allowed sites): the solver runs
     * this check when it is made.
     *
     * @param data the library data of the solve (the gson pins, {@link GsonPins})
     * @return the failed pins, for {@link #build}
     */
    public static PinCheck checkPins(ClassHierarchy hierarchy, LibraryData data) {
        List<JClass> gson = hierarchy.allClasses().filter(GsonModel::isGson).toList();
        PinnedRelease release = PinnedRelease.of(GsonPins.releases(data), gson);
        List<StandDown> failures = release.mismatches(gson).stream()
                .map(mismatch -> new StandDown("SD1", mismatch))
                .toList();
        return new PinCheck(release, failures);
    }

    /**
     * The result of SD1 ({@link #checkPins}), taken before any IR of a gson
     * class was built.
     */
    public static final class PinCheck {

        private final PinnedRelease release;

        private final List<StandDown> failures;

        private PinCheck(PinnedRelease release, List<StandDown> failures) {
            this.release = release;
            this.failures = failures;
        }

        /**
         * @param option an option that rests on the gson pins
         * @return the first failed pin; else, when the matched release is
         * not accepted for {@code option} (no line
         * {@code #! accepted <option> <premise>}, owner ruling S124-P13),
         * that stand-down (SD-ACCEPT); else null
         */
        @Nullable StandDown failure(String option) {
            if (!failures.isEmpty()) {
                return failures.get(0);
            }
            String refusal = release.refusal(option);
            return refusal == null ? null : new StandDown("SD-ACCEPT", refusal);
        }
    }

    /**
     * @return whether the option holds for this solve (no stand-down).
     */
    public boolean isActive() {
        return standDown == null;
    }

    /**
     * @return the failed check, or null if the option holds.
     */
    public @Nullable String standDownCode() {
        return standDown == null ? null : standDown.code();
    }

    public @Nullable String standDownMessage() {
        return standDown == null ? null : standDown.getMessage();
    }

    /**
     * @return every failed check in the order found (empty when the option
     * holds); the first is {@link #standDownMessage()}.
     */
    List<String> standDownReasons() {
        return standDownReasons;
    }

    /**
     * @return the kept types (classes and array types).
     */
    public Set<Type> keepSet() {
        return keep;
    }

    /**
     * @return S1, the call of {@code UnsafeAllocator#newInstance(Class)}, or
     * null when the option stood down.
     */
    public @Nullable Invoke unsafeSite() {
        return isActive() ? unsafeSite : null;
    }

    /**
     * @return whether S1 cannot receive the object: a Class object (a class
     * literal) of a class with a class file that is not kept.
     */
    public boolean dropsClassObject(Obj obj) {
        if (MergedArrayClasses.isMerged(obj)) {
            // some of its arrays may be kept, so it stays: more than their classes alone
            MergedArrayClasses.tellUnread(GsonReadClosure.class);
            return false;
        }
        if (!(obj.getAllocation() instanceof ClassLiteral literal)
                || !obj.getType().equals(typeSystem.getClassType("java.lang.Class"))) {
            return false;
        }
        Type type = literal.getTypeValue();
        return isFullyKnown(type) && !keep.contains(type);
    }

    /**
     * @return whether the call is S2 or S3 and the declaring class of the
     * constructor has a class file and is not kept.
     */
    public boolean dropsConstructor(Invoke invoke, JMethod constructor) {
        if (!isActive() || !constructorSites.contains(invoke)) {
            return false;
        }
        ClassType type = constructor.getDeclaringClass().getType();
        return isFullyKnown(type) && !keep.contains(type);
    }

    /**
     * @return whether the call is S4 and the array type of the Class object
     * (a class literal of a class with a class file) as its component type
     * is not kept; primitive components pass.
     */
    public boolean dropsArray(Invoke invoke, Obj classObj) {
        if (!isActive() || !arraySites.contains(invoke)
                || !(classObj.getAllocation() instanceof ClassLiteral literal)
                || !classObj.getType().equals(typeSystem.getClassType("java.lang.Class"))) {
            return false;
        }
        Type component = literal.getTypeValue();
        return !(component instanceof PrimitiveType) && isFullyKnown(component)
                && !keep.contains(typeSystem.getArrayType(component, 1));
    }

    static boolean isFullyKnown(Type type) {
        Type base = type instanceof ArrayType array ? array.baseType() : type;
        if (base instanceof PrimitiveType) {
            return true;
        }
        if (!(base instanceof ClassType classType)) {
            return false;
        }
        JClass c = classType.getJClass();
        return c != null && !c.isPhantom();
    }

    /**
     * The world-side checks and the seeds: the entry sites, their coverage,
     * SD2-SD4, SD6 and the {@code @JsonAdapter} value classes.
     */
    private static final class Analysis {

        private final ClassHierarchy hierarchy;

        private final TypeSystem typeSystem;

        private final List<JClass> all;

        private final Set<String> gsonNames = Sets.newSet();

        private final GsonModel model;

        private final Map<String, Boolean> related = Maps.newMap();

        private final Set<Path> entryJars;

        private final StandDowns failures;

        private boolean keepAllFields;

        Analysis(ClassHierarchy hierarchy, TypeSystem typeSystem, List<JClass> all,
                 List<JClass> gson, PinnedRelease release, GsonModel model,
                 Set<Path> entryJars, StandDowns failures) {
            this.hierarchy = hierarchy;
            this.typeSystem = typeSystem;
            this.all = all;
            this.model = model;
            this.entryJars = entryJars;
            this.failures = failures;
            for (JClass c : gson) {
                gsonNames.add(c.getName());
                gsonNames.add(ConstantScan.internalName(c));
            }
            for (String internal : release.pins().keySet()) {
                gsonNames.add(internal);
                gsonNames.add(internal.replace('/', '.'));
            }
        }

        /**
         * @return the keep set; complete only if no failure was recorded
         */
        Set<Type> run() {
            List<JClass> referencing = scanWorld();
            Coverage coverage = new Coverage(hierarchy, typeSystem, all, c -> !c.isApplication(),
                    this::isFromEntryJar, failures);
            Set<Type> start = Sets.newSet();
            for (JClass c : referencing) {
                for (JMethod m : c.getDeclaredMethods()) {
                    if (!m.isAbstract() && !m.isNative()) {
                        seedsOf(m, coverage, start);
                    }
                }
            }
            start.addAll(jsonAdapterValues());
            return KeepSet.close(typeSystem, start,
                    keepAllFields ? -1 : model.excludedModifiers, failures);
        }

        /**
         * One pass over the constant pools of every class outside gson:
         * SD3, SD4, SD6 and the classes that reference gson.
         */
        private List<JClass> scanWorld() {
            List<JClass> referencing = new ArrayList<>();
            for (JClass c : all) {
                if (GsonModel.isGson(c)) {
                    continue;
                }
                boolean[] refers = new boolean[1];
                ConstantScan.scan(c, new ConstantScan.Visitor() {
                    @Override
                    public void methodRef(String owner, String name, String desc) {
                        if (isGsonRelated(owner)) {
                            refers[0] = true;
                            if (name.equals("excludeFieldsWithModifiers")) {
                                keepAllFields = true;
                            }
                        }
                    }

                    @Override
                    public void methodHandle(String owner, String name, String desc) {
                        if (isGsonRelated(owner)) {
                            refers[0] = true;
                            JMethod target = find(owner, name, desc);
                            if (target == null || model.binding.contains(target)
                                    && target.getParamTypes().stream()
                                    .anyMatch(model::carriesType)) {
                                failures.add(new StandDown("SD3", c
                                        + " has a method handle constant of "
                                        + owner + "#" + name + desc));
                            }
                        }
                    }

                    @Override
                    public void string(String value) {
                        if (gsonNames.contains(value)) {
                            failures.add(new StandDown("SD4", c
                                    + " has the string constant " + value));
                        }
                    }
                });
                if (refers[0]) {
                    referencing.add(c);
                }
            }
            return referencing;
        }

        private boolean isGsonRelated(String owner) {
            Boolean known = related.get(owner);
            if (known == null) {
                String name = owner.replace('/', '.');
                JClass c = hierarchy.getClass(name);
                known = name.startsWith(GsonModel.PREFIX) || c != null && hasGsonSupertype(c);
                related.put(owner, known);
            }
            return known;
        }

        private boolean hasGsonSupertype(JClass c) {
            if (GsonModel.isGson(c)) {
                return true;
            }
            JClass superClass = c.getSuperClass();
            if (superClass != null && hasGsonSupertype(superClass)) {
                return true;
            }
            for (JClass i : c.getInterfaces()) {
                if (hasGsonSupertype(i)) {
                    return true;
                }
            }
            return false;
        }

        /**
         * @return the method of the name and descriptor declared in the
         * class or a supertype, or null.
         */
        private @Nullable JMethod find(String owner, String name, String desc) {
            JClass c = hierarchy.getClass(owner.replace('/', '.'));
            List<JClass> work = new ArrayList<>();
            if (c != null) {
                work.add(c);
            }
            for (int i = 0; i < work.size(); ++i) {
                JClass k = work.get(i);
                for (JMethod m : k.getDeclaredMethods()) {
                    if (m.getName().equals(name) && ConstantScan.descriptor(m).equals(desc)) {
                        return m;
                    }
                }
                JClass superClass = k.getSuperClass();
                if (superClass != null) {
                    work.add(superClass);
                }
                work.addAll(k.getInterfaces());
            }
            return null;
        }

        private void seedsOf(JMethod m, Coverage coverage, Set<Type> seeds) {
            for (Stmt stmt : m.getIR().getStmts()) {
                if (!(stmt instanceof Invoke invoke) || invoke.isDynamic()) {
                    continue;
                }
                MethodRef ref = invoke.getMethodRef();
                JMethod target = ref.resolveNullable();
                if (target == null) {
                    if (isGsonRelated(ConstantScan.internalName(ref.getDeclaringClass()))) {
                        failures.add(new StandDown("SD5", "unresolved gson call " + invoke
                                + " in " + m));
                    }
                    continue;
                }
                if (!model.binding.contains(target)) {
                    continue;
                }
                JClass caller = m.getDeclaringClass();
                if (model.sinkReaching.contains(target) && !isFromEntryJar(caller)) {
                    failures.add(new StandDown("SD2", caller + " (from " + caller.getOrigin()
                            + ") enters gson at " + target));
                }
                for (int i = 0; i < target.getParamCount(); ++i) {
                    if (model.carriesType(target.getParamType(i))) {
                        seeds.addAll(coverage.cover(m, invoke.getInvokeExp().getArg(i)));
                    }
                }
            }
        }

        /**
         * @return whether the class file of the class comes from one of the
         * jars of {@code gson-entry-jars} (an unknown origin does not).
         */
        private boolean isFromEntryJar(JClass c) {
            String origin = c.getOrigin();
            return origin != null && entryJars.contains(Path.of(origin));
        }

        private Collection<Type> jsonAdapterValues() {
            Set<Type> values = Sets.newSet();
            for (JClass c : all) {
                addAdapterValue(c.getAnnotation(JSON_ADAPTER), values);
                for (JField f : c.getDeclaredFields()) {
                    addAdapterValue(f.getAnnotation(JSON_ADAPTER), values);
                }
            }
            return values;
        }

        private void addAdapterValue(@Nullable Annotation annotation, Set<Type> values) {
            if (annotation != null) {
                Element value = annotation.getElement("value");
                if (value instanceof ClassElement classElement) {
                    values.add(typeSystem.getType(classElement.classDescriptor()));
                }
            }
        }
    }
}
