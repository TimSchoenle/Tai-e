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
import org.objectweb.asm.AnnotationVisitor;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassVisitor;
import org.objectweb.asm.FieldVisitor;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.RecordComponentVisitor;
import org.objectweb.asm.Type;
import org.objectweb.asm.TypePath;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.Options;
import pascal.taie.frontend.java.classes.AsmClassSource;
import pascal.taie.language.classes.ClassSource;

import java.lang.invoke.MethodType;
import java.lang.reflect.Array;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.function.BiConsumer;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.stream.Collectors;

/**
 * The annotations that the JVM gives at run time, with their exact values,
 * read from the class files: {@code RuntimeVisibleAnnotations} of classes,
 * fields, methods and record components,
 * {@code RuntimeVisibleParameterAnnotations} and {@code AnnotationDefault}.
 * <p>
 * It follows {@code sun.reflect.annotation} of JDK 25:
 * <ul>
 * <li>an annotation whose type has no class, is no annotation type or has
 * not the retention {@code RUNTIME} is left out ({@link #given});</li>
 * <li>a class has the inherited annotations of its superclasses, too
 * ({@link #ofClass});</li>
 * <li>a search by type also looks into the container of a repeatable
 * annotation ({@link #byType}).</li>
 * </ul>
 * The annotations that the world keeps ({@code Annotated}) do not suffice:
 * they do not tell which are visible at run time, nor a {@code char} from an
 * {@code int}, and have no default values and no record components.
 * <p>
 * {@code RuntimeVisibleTypeAnnotations} of classes, fields, methods and record
 * components are read with option {@value AnnotationProxyModel#TYPES_OPTION};
 * those inside a method body are not, as no method of the JDK gives them.
 * <p>
 * A class is read when it is asked for the first time. Not thread-safe.
 */
public final class AnnotationTable {

    private static final String RETENTION = "java/lang/annotation/Retention";

    private static final String INHERITED = "java/lang/annotation/Inherited";

    private static final String REPEATABLE = "java/lang/annotation/Repeatable";

    /**
     * A member value as the class file has it.
     */
    public sealed interface Value permits Constant, ClassValue, EnumValue, NestedValue, ArrayValue {
    }

    /**
     * A primitive value or a text.
     *
     * @param tag   the tag of the class file: one of {@code BCDFIJSZs}
     * @param value the boxed value, or the text
     */
    public record Constant(char tag, Object value) implements Value {
    }

    /**
     * @param descriptor the descriptor of the class; {@code V} is void
     */
    public record ClassValue(String descriptor) implements Value {
    }

    /**
     * @param descriptor the descriptor of the enum class
     * @param constant   the name of the constant
     */
    public record EnumValue(String descriptor, String constant) implements Value {
    }

    public record NestedValue(Written annotation) implements Value {
    }

    public record ArrayValue(List<Value> values) implements Value {
    }

    /**
     * An annotation as it is written in a class file.
     *
     * @param type    the internal name of its type
     * @param members the values that are written, in the order of the class
     *                file; a member without one has the default of the type
     */
    public record Written(String type, Map<String, Value> members) {

        @Override
        public String toString() {
            return "@" + type + members.entrySet().stream()
                    .map(e -> e.getKey() + "=" + text(e.getValue()))
                    .collect(Collectors.joining(", ", "(", ")"));
        }
    }

    /**
     * What a class file says. The keys of methods are name and descriptor,
     * those of the other members the name (of fields with the descriptor).
     *
     * @param superName  the internal name of the superclass, null for an
     *                   interface and for Object, as {@code getSuperclass}
     * @param implicit   how many parameters a constructor of this class may
     *                   have in front that the attribute does not count
     * @param parameters by the positions of the attribute
     * @param members    the descriptor of the result of each member that
     *                   {@code AnnotationType} takes for one, by its name
     * @param defaults   by the name of the member
     * @param onTypes    the type annotations, by the kind of the place and the
     *                   member, as the second and third field of a row have it
     */
    record OfClass(@Nullable String superName, boolean isAnnotation, int implicit,
                   List<Written> annotations,
                   Map<String, List<Written>> fields,
                   Map<String, List<Written>> methods,
                   Map<String, List<List<Written>>> parameters,
                   Map<String, List<Written>> components,
                   Map<String, String> members, Map<String, Value> defaults,
                   Map<Place, List<Written>> onTypes) {

        /**
         * Most classes have nothing of one kind: they share the empty map.
         */
        OfClass {
            fields = fields.isEmpty() ? Map.of() : fields;
            methods = methods.isEmpty() ? Map.of() : methods;
            parameters = parameters.isEmpty() ? Map.of() : parameters;
            components = components.isEmpty() ? Map.of() : components;
            members = members.isEmpty() ? Map.of() : members;
            defaults = defaults.isEmpty() ? Map.of() : defaults;
            onTypes = onTypes.isEmpty() ? Map.of() : onTypes;
        }
    }

    /**
     * Where a type annotation stands.
     *
     * @param kind   class, field, method or component, with {@code -type}
     * @param member the key of the member in {@link OfClass}, - for the class
     */
    record Place(String kind, String member) {
    }

    /**
     * The key of {@link #in} in the world, with option
     * {@link AnnotationProxyModel#OPTION}.
     */
    public static final String RESULT_KEY = "annotation-table";

    private final Function<String, @Nullable ClassReader> classFiles;

    /**
     * Whether the type annotations are read.
     */
    private final boolean withTypes;

    /**
     * An empty list for a class without a class file.
     */
    private final Map<String, List<OfClass>> classes = new HashMap<>();

    /**
     * @param classFiles gives the class file of an internal name, or null if
     *                   the program has no such class
     * @param withTypes  whether to read the type annotations, too
     */
    public AnnotationTable(Function<String, @Nullable ClassReader> classFiles, boolean withTypes) {
        this.classFiles = classFiles;
        this.withTypes = withTypes;
    }

    /**
     * @return whether the options of the pointer analysis ask for the model
     */
    public static boolean isRequested(Options options) {
        AnalysisOptions pta = options.getAnalyses().get(PointerAnalysis.ID);
        Object mode = pta == null || !pta.has(AnnotationProxyModel.OPTION) ? null : pta.get(AnnotationProxyModel.OPTION);
        return mode != null && !mode.equals("none");
    }

    /**
     * @return whether the options of the pointer analysis ask for the type
     * annotations, too
     */
    public static boolean isRequestedWithTypes(Options options) {
        AnalysisOptions pta = options.getAnalyses().get(PointerAnalysis.ID);
        return isRequested(options) && pta.has(AnnotationProxyModel.TYPES_OPTION)
                && pta.getBoolean(AnnotationProxyModel.TYPES_OPTION);
    }

    boolean isWithTypes() {
        return withTypes;
    }

    /**
     * Reads every class file of {@code world} now: a class releases its
     * file when its IR is built.
     */
    public static AnnotationTable in(Collection<ClassSource> world, boolean withTypes) {
        AnnotationTable table = new AnnotationTable(name -> null, withTypes);
        for (ClassSource source : world) {
            if (source instanceof AsmClassSource asm) {
                table.classes.put(asm.reader().getClassName(), List.of(Reader.read(asm.reader(), withTypes)));
            }
        }
        return table;
    }

    /**
     * The classes that join the world with a class because of its
     * annotations: those that the visible annotations and the default values
     * name, and the {@code package-info} of its package, which
     * {@code Package} loads by a name that it computes.
     *
     * @param withTypes whether the type annotations count, too
     * @return their binary names
     */
    public static Set<String> classesNamedIn(ClassReader file, boolean withTypes) {
        OfClass read = Reader.read(file, withTypes);
        Set<String> names = new LinkedHashSet<>();
        Consumer<List<Written>> each = written -> written.forEach(a -> addNames(new NestedValue(a), names));
        each.accept(read.annotations());
        read.fields().values().forEach(each);
        read.methods().values().forEach(each);
        read.parameters().values().forEach(positions -> positions.forEach(each));
        read.components().values().forEach(each);
        read.onTypes().values().forEach(each);
        read.defaults().values().forEach(value -> addNames(value, names));
        int end = file.getClassName().lastIndexOf('/');
        if (end >= 0) {
            names.add((file.getClassName().substring(0, end) + "/package-info").replace('/', '.'));
        }
        return names;
    }

    private static void addNames(Value value, Set<String> names) {
        if (value instanceof ClassValue type) {
            addName(type.descriptor(), names);
        } else if (value instanceof EnumValue constant) {
            addName(constant.descriptor(), names);
        } else if (value instanceof NestedValue nested) {
            names.add(nested.annotation().type().replace('/', '.'));
            nested.annotation().members().values().forEach(member -> addNames(member, names));
        } else if (value instanceof ArrayValue array) {
            array.values().forEach(element -> addNames(element, names));
        }
    }

    private static void addName(String descriptor, Set<String> names) {
        Type type = Type.getType(descriptor);
        Type base = type.getSort() == Type.ARRAY ? type.getElementType() : type;
        if (base.getSort() == Type.OBJECT) {
            names.add(base.getClassName());
        }
    }

    private @Nullable OfClass read(String name) {
        List<OfClass> known = classes.get(name);
        if (known == null) {
            ClassReader reader = classFiles.apply(name);
            known = reader == null ? List.of() : List.of(Reader.read(reader, withTypes));
            classes.put(name, known);
        }
        return known.isEmpty() ? null : known.get(0);
    }

    // ---------- what the JVM gives ----------

    /**
     * @return why the JVM leaves out an annotation of this type, or null if
     * it gives it
     */
    public @Nullable String leftOut(String type) {
        OfClass read = read(type);
        if (read == null) {
            return "no class";
        }
        if (!read.isAnnotation()) {
            return "no annotation type";
        }
        String retention = retentionOf(type, read);
        return retention.equals("RUNTIME") ? null : "retention " + retention;
    }

    /**
     * {@code AnnotationType} reads the retention of these two types from
     * nowhere.
     */
    private static String retentionOf(String type, OfClass read) {
        if (type.equals(RETENTION) || type.equals(INHERITED)) {
            return "RUNTIME";
        }
        Written retention = find(read.annotations(), RETENTION);
        return retention != null
                && retention.members().get("value") instanceof EnumValue policy
                ? policy.constant() : "CLASS";
    }

    private boolean isInherited(String type) {
        OfClass read = read(type);
        return read != null && !type.equals(RETENTION) && !type.equals(INHERITED)
                && find(read.annotations(), INHERITED) != null;
    }

    private static @Nullable Written find(List<Written> annotations, String type) {
        return annotations.stream().filter(a -> a.type().equals(type)).findFirst().orElse(null);
    }

    private List<Written> given(@Nullable List<Written> written) {
        return written == null ? List.of()
                : written.stream().filter(a -> leftOut(a.type()) == null).toList();
    }

    /**
     * {@code Class.getDeclaredAnnotations}.
     */
    public List<Written> declaredOfClass(String name) {
        OfClass read = read(name);
        return read == null ? List.of() : given(read.annotations());
    }

    /**
     * {@code Class.getAnnotations}: with the inherited ones.
     */
    public List<Written> ofClass(String name) {
        Map<String, Written> all = new LinkedHashMap<>();
        OfClass read = read(name);
        if (read != null && read.superName() != null) {
            for (Written above : ofClass(read.superName())) {
                if (isInherited(above.type())) {
                    all.put(above.type(), above);
                }
            }
        }
        declaredOfClass(name).forEach(a -> all.put(a.type(), a));
        return List.copyOf(all.values());
    }

    /**
     * {@code Field.getAnnotations}.
     */
    public List<Written> ofField(String owner, String name, String descriptor) {
        OfClass read = read(owner);
        return read == null ? List.of() : given(read.fields().get(name + " " + descriptor));
    }

    /**
     * {@code Method.getAnnotations} and {@code Constructor.getAnnotations}.
     */
    public List<Written> ofMethod(String owner, String name, String descriptor) {
        OfClass read = read(owner);
        return read == null ? List.of() : given(read.methods().get(name + descriptor));
    }

    /**
     * {@code RecordComponent.getAnnotations}.
     */
    public List<Written> ofComponent(String owner, String name) {
        OfClass read = read(owner);
        return read == null ? List.of() : given(read.components().get(name));
    }

    /**
     * @return the type annotations of the class and its members, each of
     * which {@code TypeAnnotationParser} can parse
     */
    List<Written> onTypesIn(String name) {
        OfClass read = read(name);
        return read == null ? List.of()
                : read.onTypes().values().stream().flatMap(written -> given(written).stream()).toList();
    }

    /**
     * {@code Executable.getParameterAnnotations}: one list per element of the
     * outer array. For a constructor the attribute may count fewer parameters
     * than the descriptor (the outer instance, name and ordinal of an enum
     * constant); the JVM then puts empty arrays in front. Where it cannot
     * tell (constructors of local classes) the result is as short as the
     * attribute; where it throws, too.
     */
    public List<List<Written>> ofParameters(String owner, String name, String descriptor) {
        OfClass read = read(owner);
        int count = Type.getArgumentTypes(descriptor).length;
        List<List<Written>> written = read == null ? null
                : read.parameters().get(name + descriptor);
        if (written == null) {
            return Collections.nCopies(count, List.of());
        }
        List<List<Written>> all = new ArrayList<>();
        if (name.equals("<init>") && read.implicit() > 0
                && written.size() + read.implicit() == count) {
            all.addAll(Collections.nCopies(read.implicit(), List.of()));
        }
        written.forEach(each -> all.add(given(each)));
        return List.copyOf(all);
    }

    /**
     * {@code AnnotatedElement.getAnnotationsByType} of an element that
     * inherits nothing, and {@code getDeclaredAnnotationsByType} of a class:
     * the annotation of the type, and those in the container of the type.
     */
    public List<Written> byType(List<Written> annotations, String type) {
        List<Written> result = new ArrayList<>();
        Written direct = find(annotations, type);
        if (direct != null) {
            result.add(direct);
        }
        String containerType = containerOf(type);
        Written container = containerType == null ? null : find(annotations, containerType);
        if (container != null
                && container.members().get("value") instanceof ArrayValue contained) {
            List<Written> indirect = contained.values().stream()
                    .filter(NestedValue.class::isInstance)
                    .map(v -> ((NestedValue) v).annotation()).toList();
            boolean containerFirst = direct == null
                    || annotations.indexOf(container) < annotations.indexOf(direct);
            result.addAll(containerFirst ? 0 : 1, indirect);
        }
        return List.copyOf(result);
    }

    /**
     * {@code Class.getAnnotationsByType}: an inherited type is looked for in
     * the superclasses if the class has none itself.
     */
    public List<Written> byTypeOfClass(String name, String type) {
        List<Written> result = byType(declaredOfClass(name), type);
        OfClass read = read(name);
        return result.isEmpty() && read != null && read.superName() != null && isInherited(type)
                ? byTypeOfClass(read.superName(), type) : result;
    }

    /**
     * @return the type whose value holds several annotations of the
     * repeatable {@code type}, or null
     */
    private @Nullable String containerOf(String type) {
        OfClass read = read(type);
        Written repeatable = read == null ? null : find(read.annotations(), REPEATABLE);
        return repeatable != null
                && repeatable.members().get("value") instanceof ClassValue container
                ? internalName(container.descriptor()) : null;
    }

    /**
     * {@code Method.getDefaultValue}.
     */
    public @Nullable Value defaultOf(String owner, String member) {
        OfClass read = read(owner);
        return read == null ? null : read.defaults().get(member);
    }

    /**
     * The values that the JVM keeps for the annotation: the defaults of its
     * type, replaced by what is written; a value of no member of the type is
     * left out. A value that does not fit the result of its member, or names
     * something the program does not have, is given as it is written: the
     * caller has to tell what the JVM makes of it.
     */
    public Map<String, Value> valuesOf(Written annotation) {
        Map<String, Value> values = new LinkedHashMap<>();
        OfClass type = read(annotation.type());
        if (type != null) {
            type.defaults().forEach((member, value) -> {
                if (type.members().containsKey(member)) {
                    values.put(member, value);
                }
            });
            annotation.members().forEach((member, value) -> {
                if (type.members().containsKey(member)) {
                    values.put(member, value);
                }
            });
        }
        return values;
    }

    /**
     * @return the descriptor of the result of a member, or null if the type
     * has no such member
     */
    public @Nullable String resultOf(String type, String member) {
        OfClass read = read(type);
        return read == null ? null : read.members().get(member);
    }

    /**
     * {@code RecordComponent.getAnnotations} of every component of a record.
     */
    public List<List<Written>> ofComponents(String owner) {
        OfClass read = read(owner);
        return read == null ? List.of() : read.components().values().stream().map(this::given).toList();
    }

    /**
     * @return the types for which {@link #byType} finds something: those of
     * the annotations and those of which one is the container
     */
    public Set<String> typesToAsk(List<Written> annotations) {
        Set<String> types = new LinkedHashSet<>();
        for (Written each : annotations) {
            types.add(each.type());
            if (each.members().get("value") instanceof ArrayValue contained) {
                for (Value value : contained.values()) {
                    if (value instanceof NestedValue nested
                            && each.type().equals(containerOf(nested.annotation().type()))) {
                        types.add(nested.annotation().type());
                    }
                }
            }
        }
        return types;
    }

    /**
     * @return the types for which {@link #byTypeOfClass} can find something
     * at the class, with {@code above} or in a superclass
     */
    public Set<String> typesToAsk(String name, boolean above) {
        Set<String> types = typesToAsk(declaredOfClass(name));
        OfClass read = read(name);
        if (above && read != null && read.superName() != null) {
            types.addAll(typesToAsk(read.superName(), true));
        }
        return types;
    }

    private static String internalName(String descriptor) {
        return Type.getType(descriptor).getInternalName();
    }

    // ---------- as rows ----------

    /**
     * @return every annotation and default value that the classes have, as
     * lines in a fixed order: the kind of place, the class, the member,
     * the position (of a parameter, else -), the annotation's type, why the
     * JVM leaves it out (or {@code given}) and the values. A control
     * character, a backslash and a quote in a text are escaped, so that a
     * line is one row and the text can be read back exactly.
     */
    public List<String> rows(Collection<String> names) {
        List<String> rows = new ArrayList<>();
        for (String name : names) {
            OfClass read = read(name);
            if (read == null) {
                continue;
            }
            read.annotations().forEach(a -> rows.add(row("class", name, "-", "-", a)));
            addRows(rows, "field", name, read.fields());
            addRows(rows, "method", name, read.methods());
            read.parameters().forEach((member, positions) -> {
                for (int i = 0; i < positions.size(); ++i) {
                    for (Written each : positions.get(i)) {
                        rows.add(row("parameter", name, member, String.valueOf(i), each));
                    }
                }
            });
            addRows(rows, "component", name, read.components());
            read.onTypes().forEach((place, annotations) -> annotations.forEach(a ->
                    rows.add(row(place.kind(), name, place.member(), "-", a))));
            read.defaults().forEach((member, value) -> rows.add(String.join("\t",
                    "default", name, member, "-", "-", "given", text(value))));
        }
        Collections.sort(rows);
        return rows;
    }

    private void addRows(List<String> rows, String kind, String owner,
                         Map<String, List<Written>> members) {
        members.forEach((member, annotations) ->
                annotations.forEach(a -> rows.add(row(kind, owner, member, "-", a))));
    }

    private String row(String kind, String owner, String member, String position,
                       Written annotation) {
        String reason = leftOut(annotation.type());
        return String.join("\t", kind, owner, member, position, annotation.type(),
                reason == null ? "given" : reason, annotation.toString());
    }

    /**
     * The value with its tag, so that no two values have the same text.
     */
    static String text(Value value) {
        if (value instanceof Constant constant) {
            return constant.tag() == 's' ? '"' + escaped((String) constant.value()) + '"'
                    : constant.tag() + ":" + (constant.value() instanceof Character c
                    ? String.valueOf((int) c) : constant.value());
        } else if (value instanceof ClassValue type) {
            return "c:" + type.descriptor();
        } else if (value instanceof EnumValue constant) {
            return "e:" + constant.descriptor() + "." + constant.constant();
        } else if (value instanceof NestedValue nested) {
            return nested.annotation().toString();
        } else {
            return ((ArrayValue) value).values().stream().map(AnnotationTable::text)
                    .collect(Collectors.joining(", ", "[", "]"));
        }
    }

    private static String escaped(String text) {
        StringBuilder result = new StringBuilder(text.length());
        for (int i = 0; i < text.length(); ++i) {
            char c = text.charAt(i);
            if (c == '\\' || c == '"') {
                result.append('\\').append(c);
            } else if (Character.isISOControl(c) || Character.isSurrogate(c)
                    || c == '\u2028' || c == '\u2029') {
                result.append(String.format("\\u%04x", (int) c));
            } else {
                result.append(c);
            }
        }
        return result.toString();
    }

    // ---------- the class file ----------

    private static final class Reader extends ClassVisitor {

        private final List<Written> annotations = new ArrayList<>();

        private final Map<String, List<Written>> fields = new TreeMap<>();

        private final Map<String, List<Written>> methods = new TreeMap<>();

        private final Map<String, List<List<Written>>> parameters = new TreeMap<>();

        private final Map<String, List<Written>> components = new TreeMap<>();

        private final Map<String, String> members = new TreeMap<>();

        private final Map<String, Value> defaults = new TreeMap<>();

        private final Map<Place, List<Written>> onTypes = new LinkedHashMap<>();

        private final boolean withTypes;

        private String name;

        private @Nullable String superName;

        private int access;

        private int implicit;

        private Reader(boolean withTypes) {
            super(Opcodes.ASM9);
            this.withTypes = withTypes;
        }

        private static OfClass read(ClassReader file, boolean withTypes) {
            Reader reader = new Reader(withTypes);
            file.accept(reader, ClassReader.SKIP_CODE | ClassReader.SKIP_FRAMES);
            boolean isInterface = (reader.access & Opcodes.ACC_INTERFACE) != 0;
            return new OfClass(isInterface ? null : reader.superName,
                    (reader.access & Opcodes.ACC_ANNOTATION) != 0, reader.implicit,
                    reader.annotations, reader.fields, reader.methods, reader.parameters,
                    reader.components, reader.members, reader.defaults, reader.onTypes);
        }

        @Override
        public void visit(int version, int access, String name, String signature,
                          String superName, String[] interfaces) {
            this.name = name;
            this.access = access;
            this.superName = superName;
            if ((access & Opcodes.ACC_ENUM) != 0) {
                implicit = 2; // name and ordinal
            }
        }

        @Override
        public void visitInnerClass(String name, @Nullable String outerName,
                                    @Nullable String innerName, int access) {
            if (name.equals(this.name) && outerName != null && innerName != null
                    && (access & (Opcodes.ACC_STATIC | Opcodes.ACC_INTERFACE)) == 0) {
                implicit = 1; // the outer instance of a member class
            }
        }

        @Override
        public @Nullable AnnotationVisitor visitAnnotation(String descriptor, boolean visible) {
            return visible ? new Values(descriptor, annotations::add) : null;
        }

        @Override
        public @Nullable AnnotationVisitor visitTypeAnnotation(
                int typeRef, @Nullable TypePath path, String descriptor, boolean visible) {
            return onType("class-type", "-", descriptor, visible);
        }

        private @Nullable AnnotationVisitor onType(String kind, String member, String descriptor,
                                                   boolean visible) {
            return visible && withTypes ? new Values(descriptor, a -> onTypes
                    .computeIfAbsent(new Place(kind, member), p -> new ArrayList<>()).add(a)) : null;
        }

        @Override
        public FieldVisitor visitField(int access, String name, String descriptor,
                                       String signature, Object value) {
            return new FieldVisitor(Opcodes.ASM9) {
                @Override
                public @Nullable AnnotationVisitor visitAnnotation(String type, boolean visible) {
                    return visible ? new Values(type, to(fields, name + " " + descriptor)) : null;
                }

                @Override
                public @Nullable AnnotationVisitor visitTypeAnnotation(
                        int typeRef, @Nullable TypePath path, String type, boolean visible) {
                    return onType("field-type", name + " " + descriptor, type, visible);
                }
            };
        }

        @Override
        public RecordComponentVisitor visitRecordComponent(String name, String descriptor,
                                                           String signature) {
            return new RecordComponentVisitor(Opcodes.ASM9) {
                @Override
                public @Nullable AnnotationVisitor visitAnnotation(String type, boolean visible) {
                    return visible ? new Values(type, to(components, name)) : null;
                }

                @Override
                public @Nullable AnnotationVisitor visitTypeAnnotation(
                        int typeRef, @Nullable TypePath path, String type, boolean visible) {
                    return onType("component-type", name, type, visible);
                }
            };
        }

        @Override
        public MethodVisitor visitMethod(int access, String name, String descriptor,
                                         String signature, String[] exceptions) {
            String key = name + descriptor;
            if ((access & (Opcodes.ACC_PUBLIC | Opcodes.ACC_ABSTRACT | Opcodes.ACC_SYNTHETIC))
                    == (Opcodes.ACC_PUBLIC | Opcodes.ACC_ABSTRACT) && descriptor.startsWith("()")) {
                members.put(name, descriptor.substring(2));
            }
            return new MethodVisitor(Opcodes.ASM9) {

                @Override
                public AnnotationVisitor visitAnnotationDefault() {
                    return new Values(value -> defaults.put(name, value));
                }

                @Override
                public @Nullable AnnotationVisitor visitAnnotation(String type, boolean visible) {
                    return visible ? new Values(type, to(methods, key)) : null;
                }

                @Override
                public @Nullable AnnotationVisitor visitTypeAnnotation(
                        int typeRef, @Nullable TypePath path, String type, boolean visible) {
                    return onType("method-type", key, type, visible);
                }

                @Override
                public void visitAnnotableParameterCount(int count, boolean visible) {
                    if (visible) {
                        List<List<Written>> positions = new ArrayList<>();
                        for (int i = 0; i < count; ++i) {
                            positions.add(new ArrayList<>());
                        }
                        parameters.put(key, positions);
                    }
                }

                @Override
                public @Nullable AnnotationVisitor visitParameterAnnotation(
                        int parameter, String type, boolean visible) {
                    return visible ? new Values(type,
                            a -> parameters.get(key).get(parameter).add(a)) : null;
                }
            };
        }

        private static Consumer<Written> to(Map<String, List<Written>> members, String key) {
            return a -> members.computeIfAbsent(key, k -> new ArrayList<>()).add(a);
        }
    }

    /**
     * Reads the values of an annotation, the elements of an array or one
     * default value; the last two have no names.
     */
    private static final class Values extends AnnotationVisitor {

        /**
         * Where a value goes: its name, if it has one, and the value.
         */
        private final BiConsumer<@Nullable String, Value> each;

        private final Runnable end;

        private Values(BiConsumer<@Nullable String, Value> each, Runnable end) {
            super(Opcodes.ASM9);
            this.each = each;
            this.end = end;
        }

        /**
         * An annotation.
         */
        private Values(String descriptor, Consumer<Written> target) {
            this(descriptor, target, new LinkedHashMap<>());
        }

        private Values(String descriptor, Consumer<Written> target, Map<String, Value> members) {
            this(members::put, () -> target.accept(new Written(
                    internalName(descriptor), Collections.unmodifiableMap(members))));
        }

        /**
         * A default value.
         */
        private Values(Consumer<Value> target) {
            this((name, value) -> target.accept(value), () -> {
            });
        }

        @Override
        public void visit(@Nullable String name, Object value) {
            if (value.getClass().isArray()) { // of a primitive type
                List<Value> values = new ArrayList<>();
                for (int i = 0; i < Array.getLength(value); ++i) {
                    values.add(constant(Array.get(value, i)));
                }
                each.accept(name, new ArrayValue(List.copyOf(values)));
            } else {
                each.accept(name, value instanceof Type type
                        ? new ClassValue(type.getDescriptor()) : constant(value));
            }
        }

        private static Constant constant(Object value) {
            return new Constant(value instanceof String ? 's'
                    : Type.getDescriptor(unboxed(value)).charAt(0), value);
        }

        private static Class<?> unboxed(Object value) {
            return MethodType.methodType(value.getClass()).unwrap().returnType();
        }

        @Override
        public void visitEnum(@Nullable String name, String descriptor, String value) {
            each.accept(name, new EnumValue(descriptor, value));
        }

        @Override
        public AnnotationVisitor visitAnnotation(@Nullable String name, String descriptor) {
            return new Values(descriptor, a -> each.accept(name, new NestedValue(a)));
        }

        @Override
        public AnnotationVisitor visitArray(@Nullable String name) {
            List<Value> values = new ArrayList<>();
            return new Values((none, value) -> values.add(value),
                    () -> each.accept(name, new ArrayValue(List.copyOf(values))));
        }

        @Override
        public void visitEnd() {
            end.run();
        }
    }
}
