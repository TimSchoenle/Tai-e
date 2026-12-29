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
import pascal.taie.frontend.java.classes.DefaultClassLoader;
import pascal.taie.frontend.java.classes.PhantomClassBuilder;
import pascal.taie.frontend.java.classes.PhantomClassSource;
import pascal.taie.language.annotation.AnnotationHolder;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JClassLoader;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Collection;
import java.util.EnumSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * The classes that {@code java.lang.reflect.Proxy} makes at run time: final,
 * a subclass of {@code Proxy} that implements a list of interfaces. Every
 * method of these, default methods included, and {@code hashCode},
 * {@code equals} and {@code toString} call the {@code InvocationHandler} of
 * the object ({@link ProxyBody}); the public constructor takes the handler
 * ({@link ProxyConstructor}). The choice of the methods follows
 * {@code java.lang.reflect.ProxyGenerator} of JDK 25.
 * <p>
 * The name of a made class holds its interfaces in their order, so that it
 * depends on nothing else, and a tool that reads a finished result can make
 * the class again. A class is added to the class hierarchy at its first use
 * and reused by later analyses of the same world.
 */
public final class ProxyClasses {

    static final String PROXY = "java.lang.reflect.Proxy";

    private static final String CONSTRUCTOR = "<" + PROXY
            + ": void <init>(java.lang.reflect.InvocationHandler)>";

    /**
     * Prefix of the name of every made class.
     */
    static final String NAME_PREFIX = "pascal.taie.proxy.Proxy$";

    /**
     * A character of {@link #nameOf}, or an escaped one.
     */
    private static final Pattern NAME_PART = Pattern.compile("[a-zA-Z0-9]|_([0-9a-f]{4})");

    private static final Map<ClassHierarchy, Map<String, Made>> REGISTRY =
            new IdentityHashMap<>();

    static {
        World.registerResetCallback(ProxyClasses::clearRegistry);
    }

    private final ClassHierarchy hierarchy;

    private final TypeSystem typeSystem;

    /**
     * A made class, or the reason why the JVM makes none.
     *
     * @param methods the static field of each {@code Method} object, and the
     *                method that this object stands for
     */
    record Made(@Nullable ClassType type, Map<JField, JMethod> methods,
                @Nullable String refusal) {

        private static Made refused(String reason) {
            return new Made(null, Map.of(), reason);
        }
    }

    /**
     * A method of the class: the method it hands to the handler, its result
     * type and the exceptions it may throw.
     */
    private static final class Declared {

        private final JMethod method;

        private final Type returnType;

        private List<ClassType> exceptions;

        private Declared(JMethod method) {
            this.method = method;
            this.returnType = method.getReturnType();
            this.exceptions = method.getExceptions();
        }
    }

    ProxyClasses(ClassHierarchy hierarchy, TypeSystem typeSystem) {
        this.hierarchy = hierarchy;
        this.typeSystem = typeSystem;
    }

    /**
     * For a rule that lists the subclasses of a type during the solve: which
     * made classes there are by then depends on the order of the solve. A
     * program that finds one by its name asks for a class that the analysis
     * does not know; such a call stays reported
     * ({@link UnresolvedReflection}).
     */
    static boolean isMade(JClass jclass) {
        return jclass.getName().startsWith(NAME_PREFIX);
    }

    /**
     * The made class of a name, for a tool that reads a finished result. The
     * hierarchy gives none for it, as a program does not find one by name
     * either. The class is made here if the world does not have it yet, with
     * the same methods and bodies.
     *
     * @return the class, or null if the name is none of a made class, one of
     * its interfaces is not in the world, or the JVM makes no such class
     */
    public static @Nullable JClass byName(ClassHierarchy hierarchy, TypeSystem typeSystem,
                                          String name) {
        List<JClass> interfaces = interfacesOf(hierarchy, name);
        if (interfaces == null) {
            return null;
        }
        ClassType type = new ProxyClasses(hierarchy, typeSystem).of(interfaces).type();
        return type == null ? null : type.getJClass();
    }

    /**
     * @return the classes of the list a name of {@link #nameOf} holds, or
     * null if it is no such name or one of them is not in the world
     */
    private static @Nullable List<JClass> interfacesOf(ClassHierarchy hierarchy, String name) {
        if (!name.startsWith(NAME_PREFIX)) {
            return null;
        }
        StringBuilder list = new StringBuilder();
        Matcher part = NAME_PART.matcher(name).region(NAME_PREFIX.length(), name.length());
        while (part.lookingAt()) {
            list.append(part.group(1) == null ? part.group()
                    : String.valueOf((char) Integer.parseInt(part.group(1), 16)));
            part.region(part.end(), name.length());
        }
        List<JClass> interfaces = new ArrayList<>();
        for (String each : list.toString().split(",")) {
            JClass type = each.isEmpty() ? null : hierarchy.getClass(each);
            if (type == null || type.isPhantom()) {
                return null;
            }
            interfaces.add(type);
        }
        return name.equals(nameOf(interfaces)) ? interfaces : null;
    }

    private static synchronized void clearRegistry() {
        REGISTRY.clear();
    }

    /**
     * @param interfaces classes of the world, none of them phantom
     */
    Made of(List<JClass> interfaces) {
        synchronized (ProxyClasses.class) {
            Map<String, Made> made = REGISTRY.computeIfAbsent(hierarchy, h -> Maps.newLinkedHashMap());
            String name = nameOf(interfaces);
            Made known = made.get(name);
            if (known == null) {
                known = create(interfaces, name);
                made.put(name, known);
            }
            return known;
        }
    }

    /**
     * @return the class name, which differs for different lists: every
     * character but an ASCII letter or digit is escaped as {@code _} and
     * four hex digits.
     */
    static String nameOf(List<JClass> interfaces) {
        StringBuilder name = new StringBuilder(NAME_PREFIX);
        for (JClass each : interfaces) {
            (each.getName() + ',').chars().forEach(c -> {
                if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
                        || (c >= '0' && c <= '9')) {
                    name.append((char) c);
                } else {
                    name.append('_').append(String.format("%04x", c));
                }
            });
        }
        return name.toString();
    }

    private Made create(List<JClass> interfaces, String name) {
        if (hierarchy.getClass(name) != null) {
            throw new IllegalStateException("the program has a class " + name);
        }
        for (JClass each : interfaces) {
            if (!each.isInterface()) {
                return Made.refused(each.getName() + " is not an interface");
            }
        }
        if (Sets.newSet(interfaces).size() != interfaces.size()) {
            return Made.refused("repeated interface");
        }
        Map<String, List<Declared>> declared = declaredMethods(interfaces);
        for (List<Declared> same : declared.values()) {
            if (!haveCompatibleResults(same)) {
                return Made.refused("incompatible result types of " + same.get(0).method);
            }
        }
        return build(interfaces, name, declared.values().stream().flatMap(List::stream).toList());
    }

    /**
     * @return the methods by name and parameter types, in the order of the
     * JVM: those of Object, then the methods of each interface. The first of
     * several with the same result type is the one the handler is given.
     */
    private Map<String, List<Declared>> declaredMethods(List<JClass> interfaces) {
        Map<String, List<Declared>> declared = Maps.newLinkedHashMap();
        JClass object = typeSystem.objectType().getJClass();
        for (String subsignature : List.of("int hashCode()", "boolean equals(java.lang.Object)",
                "java.lang.String toString()")) {
            add(declared, object.getDeclaredMethods().stream()
                    .filter(m -> m.getSubsignature().toString().equals(subsignature))
                    .findFirst().orElseThrow());
        }
        for (JClass each : interfaces) {
            for (JMethod method : publicMethods(each)) {
                add(declared, method);
            }
        }
        return declared;
    }

    private void add(Map<String, List<Declared>> declared, JMethod method) {
        List<Declared> same = declared.computeIfAbsent(
                method.getName() + method.getParamTypes(), k -> new ArrayList<>());
        for (Declared other : same) {
            if (other.returnType.equals(method.getReturnType())) {
                List<ClassType> both = new ArrayList<>();
                addCompatible(method.getExceptions(), other.exceptions, both);
                addCompatible(other.exceptions, method.getExceptions(), both);
                other.exceptions = both;
                return;
            }
        }
        same.add(new Declared(method));
    }

    /**
     * Adds the exceptions of {@code from} that {@code with} allows, too.
     */
    private void addCompatible(List<ClassType> from, List<ClassType> with, List<ClassType> result) {
        for (ClassType exception : from) {
            if (!result.contains(exception)
                    && with.stream().anyMatch(w -> typeSystem.isSubtype(w, exception))) {
                result.add(exception);
            }
        }
    }

    /**
     * @return the methods that {@code Class.getMethods()} gives for an
     * interface, without the static ones
     */
    private static List<JMethod> publicMethods(JClass type) {
        List<JMethod> methods = new ArrayList<>();
        collect(type, methods, Sets.newSet());
        return methods;
    }

    private static void collect(JClass type, List<JMethod> methods, Set<JClass> visited) {
        if (!visited.add(type)) {
            return;
        }
        for (JMethod method : type.getDeclaredMethods()) {
            if (!method.isPublic() || method.isStatic()
                    || methods.stream().anyMatch(m -> isOverridden(method, m))) {
                continue;
            }
            methods.removeIf(m -> isOverridden(m, method));
            methods.add(method);
        }
        type.getInterfaces().forEach(i -> collect(i, methods, visited));
    }

    private static boolean isOverridden(JMethod method, JMethod by) {
        return method.getSubsignature().equals(by.getSubsignature())
                && isBelow(by.getDeclaringClass(), method.getDeclaringClass());
    }

    private static boolean isBelow(JClass type, JClass above) {
        return type.equals(above)
                || type.getInterfaces().stream().anyMatch(i -> isBelow(i, above));
    }

    /**
     * @return whether one class can have all these methods: a single one, or
     * reference results of which one is a subtype of all others
     */
    private boolean haveCompatibleResults(List<Declared> same) {
        return same.size() == 1
                || same.stream().allMatch(d -> d.returnType instanceof ReferenceType)
                && same.stream().anyMatch(d -> same.stream()
                .allMatch(other -> typeSystem.isSubtype(other.returnType, d.returnType)));
    }

    private Made build(List<JClass> interfaces, String name, List<Declared> declared) {
        PhantomClassSource source = new PhantomClassSource(name, true);
        JClassLoader loader = new DefaultClassLoader(List.of(source));
        JClass jclass = loader.loadClass(name);
        JClass proxy = hierarchy.getJREClass(PROXY);
        ClassType type = typeSystem.getClassType(loader, name);
        Map<JField, JMethod> handed = Maps.newLinkedHashMap();
        List<JMethod> methods = new ArrayList<>();
        JMethod above = hierarchy.getMethod(CONSTRUCTOR);
        if (above == null) {
            throw new IllegalStateException("no " + CONSTRUCTOR + " in this JDK");
        }
        methods.add(new JMethod(jclass, above.getName(), EnumSet.of(Modifier.PUBLIC),
                above.getParamTypes(), above.getReturnType(), List.of(), null,
                AnnotationHolder.emptyHolder(), null, null, new ProxyConstructor(above)));
        for (Declared each : declared) {
            JField field = new JField(jclass, "m" + handed.size(),
                    EnumSet.of(Modifier.PRIVATE, Modifier.STATIC, Modifier.FINAL),
                    typeSystem.getClassType(ClassNames.METHOD), null,
                    AnnotationHolder.emptyHolder(), null);
            handed.put(field, each.method);
            methods.add(new JMethod(jclass, each.method.getName(),
                    EnumSet.of(Modifier.PUBLIC, Modifier.FINAL),
                    each.method.getParamTypes(), each.returnType, each.exceptions, null,
                    AnnotationHolder.emptyHolder(), null, null,
                    new ProxyBody(hierarchy, typeSystem, field)));
        }
        jclass.build(new PhantomClassBuilder(typeSystem, source) {

            @Override
            public Set<Modifier> getModifiers() {
                return EnumSet.of(Modifier.PUBLIC, Modifier.FINAL, Modifier.SYNTHETIC);
            }

            @Override
            public ClassType getClassType() {
                return type;
            }

            @Override
            public @Nullable JClass getSuperClass() {
                return proxy;
            }

            @Override
            public Collection<JClass> getInterfaces() {
                return interfaces;
            }

            @Override
            public Collection<JField> getDeclaredFields() {
                return handed.keySet();
            }

            @Override
            public Collection<JMethod> getDeclaredMethods() {
                return methods;
            }

            @Override
            public boolean isPhantom() {
                return false;
            }
        });
        hierarchy.addClass(jclass);
        return new Made(type, handed, null);
    }
}
