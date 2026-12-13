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
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.Literal;
import pascal.taie.ir.exp.MethodHandle;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.net.URI;
import java.nio.file.FileSystem;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BiPredicate;
import java.util.function.Function;
import java.util.function.Predicate;
import java.util.stream.Stream;

/**
 * Option {@code reflection-openers-site-members}: at seven
 * {@code setAccessible(true)} call sites of {@code java.base} the object
 * made accessible is only a member of the shape the site's own lookup
 * returns, so the {@code setAccessible} handler of
 * {@link ReflectiveActionModel} opens only members of that shape there.
 * The analysis gives these sites the members of a merged pool (a Method
 * variable fed by a lookup whose body it cannot follow per receiver); a
 * member of another shape never reaches the site at run time. JDK 25.0.5
 * source:
 * <ul>
 * <li>{@code ServiceLoader.findStaticProviderMethod(Class)}: the Method is
 * an element of {@code LANG_ACCESS.getDeclaredPublicMethods(clazz,
 * "provider")} with {@code Modifier.isStatic}; {@code System}'s only
 * {@code JavaLangAccess} passes it to {@code Class.getDeclaredPublicMethods
 * (name, parameterTypes)}, which keeps of
 * {@code privateGetDeclaredMethods(true)} (public declared methods) the
 * copies of those named {@code name} whose parameter types equal the empty
 * array: {@link Shape#PROVIDER};</li>
 * <li>{@code ServiceLoader.getConstructor(Class)}: {@code clazz.getConstructor()}
 * (else {@code fail} throws): {@link Shape#PUBLIC_NO_ARG_CONSTRUCTOR};</li>
 * <li>{@code ObjectStreamClass.getExternalizableConstructor(Class)}:
 * {@code cl.getDeclaredConstructor((Class<?>[]) null)}; {@code getConstructor0}
 * returns a declared constructor whose parameter types
 * {@code arrayContentsEq} a null array, i.e. none, and the public check
 * comes after the {@code setAccessible}: {@link Shape#NO_ARG_CONSTRUCTOR};</li>
 * <li>{@code Class.getEnumConstantsShared()}: {@code getMethod("values")},
 * a public method of that name without parameters:
 * {@link Shape#PUBLIC_NO_ARG_VALUES};</li>
 * <li>{@code ReflectionFactory.newConstructorForExternalization(Class)} and
 * {@code ResourceBundle$ResourceBundleProviderHelper.newResourceBundle(Class)}:
 * {@code cl.getConstructor()}; {@code ResourceBundle$Control.newBundle0}:
 * {@code getDeclaredConstructor()} and a throw unless it is public, before
 * the {@code setAccessible}: {@link Shape#PUBLIC_NO_ARG_CONSTRUCTOR}.</li>
 * </ul>
 * A Field object never reaches these sites. Every member the JDK code can
 * pass to the site has the site's shape, so every opening the site can make
 * at run time is kept; the other members are opened (or not) by the other
 * sites as before.
 * <p>
 * A site applies only when the world reads the JDK the analysis runs on,
 * the class files its shape rests on have one of the site's SHA-256 pins
 * each (JDK 25.0.5, the client runs; JDK 17.0.21, the tests run, only for
 * the two sites of the same source shape there): the site's own class, and
 * for {@code findStaticProviderMethod}, whose shape rests on JDK-internal
 * code, also {@code Class}, {@code System} and {@code System$1} (the
 * {@code JavaLangAccess}); and the method has
 * exactly one {@code setAccessible(boolean)} call; otherwise the site keeps
 * the rule without the option (logged).
 * <p>
 * Option {@code reflection-openers-site-members-wide} adds the sites of
 * {@link #WIDE_SITES}: every further {@code setAccessible(true)} site of
 * {@code java.base} (and {@code jdk.jfr}'s {@code EventControl}) whose own
 * lookup bounds the member, each with its source reason at its shape, and
 * narrower shapes for three sites above. A site of both lists takes the
 * narrower shape. Where the shape rests on the arguments the callers of a
 * private method pass (a site marked caller-bound), every class of the
 * method's nest (the class and the classes named after it with a
 * {@code $}; the pinned class file's {@code NestMembers} lists only those)
 * that calls the method must be pinned too; otherwise the site keeps the
 * rule without the option (logged).
 */
final class OpenerSiteMembers {

    private static final Logger logger = LoggerFactory.getLogger(OpenerSiteMembers.class);

    /** The option that turns the rule on. */
    static final String OPTION = "reflection-openers-site-members";

    /** The option that adds the sites of {@link #WIDE_SITES}. */
    static final String WIDE_OPTION = "reflection-openers-site-members-wide";

    /** The members a site may make accessible. */
    interface MemberShape {

        /**
         * @return whether {@code member} may be the object made accessible
         * at a site of this shape
         */
        boolean admits(ClassMember member, ClassHierarchy hierarchy);
    }

    /** The member shapes the sites admit. */
    enum Shape implements MemberShape {
        /** A public static method {@code provider()} without parameters. */
        PROVIDER(method(m -> m.getName().equals("provider") && m.isPublic() && m.isStatic()
                && m.getParamCount() == 0)),
        /** A constructor without parameters. */
        NO_ARG_CONSTRUCTOR(method(m -> m.isConstructor() && m.getParamCount() == 0)),
        /** A public constructor without parameters. */
        PUBLIC_NO_ARG_CONSTRUCTOR(method(m -> m.isConstructor() && m.isPublic() && m.getParamCount() == 0)),
        /** A public method {@code values()} without parameters. */
        PUBLIC_NO_ARG_VALUES(method(m -> m.getName().equals("values") && m.isPublic()
                && m.getParamCount() == 0)),
        /**
         * {@code AnnotationSupport.getValueArray}: a copy of
         * {@code AnnotationType.members().get("value")}, a public abstract
         * non-synthetic method {@code value()} without parameters that an
         * annotation interface declares.
         */
        ANNOTATION_VALUE(method(m -> m.getName().equals("value") && m.isPublic() && m.isAbstract()
                && !Modifier.hasSynthetic(m.getModifiers()) && m.getParamCount() == 0
                && Modifier.hasAnnotation(m.getDeclaringClass().getModifiers()))),
        /**
         * {@code ObjectStreamClass.canonicalRecordCtr}: a constructor of a
         * record class ({@code getRecordComponents()} is null otherwise),
         * whose superclass is {@code java.lang.Record}.
         */
        RECORD_CONSTRUCTOR(method(m -> m.isConstructor() && isRecordClass(m.getDeclaringClass()))),
        /**
         * {@code ObjectStreamClass.getExternalizableConstructor}, called
         * only for an {@code Externalizable} class: a constructor without
         * parameters of such a class.
         */
        EXTERNALIZABLE_NO_ARG_CONSTRUCTOR((member, h) -> member instanceof JMethod m && m.isConstructor()
                && m.getParamCount() == 0 && isSubtype(h, "java.io.Externalizable", m.getDeclaringClass())),
        /**
         * {@code ReflectionFactory.newConstructorForExternalization}, which
         * returns null for a class that is not {@code Externalizable}: a
         * public constructor without parameters of such a class.
         */
        EXTERNALIZABLE_PUBLIC_NO_ARG_CONSTRUCTOR((member, h) -> member instanceof JMethod m
                && m.isConstructor() && m.isPublic() && m.getParamCount() == 0
                && isSubtype(h, "java.io.Externalizable", m.getDeclaringClass())),
        /**
         * {@code Class.getEnumConstantsShared}, which returns null unless
         * {@code isEnum()} (the enum flag and the superclass
         * {@code java.lang.Enum}): {@code getMethod("values")} of such a
         * class, a public method {@code values()} without parameters that
         * it or one of its interfaces declares ({@code Enum} and
         * {@code Object} declare none).
         */
        ENUM_VALUES(method(m -> m.getName().equals("values") && m.isPublic() && m.getParamCount() == 0
                && (isEnumClass(m.getDeclaringClass()) || m.getDeclaringClass().isInterface()))),
        /**
         * {@code ObjectStreamClass.getPrivateMethod}, called only for a
         * {@code Serializable} class with {@code writeObject},
         * {@code readObject} and {@code readObjectNoData}:
         * {@code cl.getDeclaredMethod(name, argTypes)}; the modifier and
         * return checks come after the {@code setAccessible}.
         */
        SERIAL_PRIVATE_METHOD((member, h) -> member instanceof JMethod m && isReadWriteObject(m)
                && isSubtype(h, "java.io.Serializable", m.getDeclaringClass())),
        /**
         * {@code ReflectionFactory.findReadWriteObjectForSerialization}
         * (JDK 25 callers: {@code readObject(ObjectInputStream)},
         * {@code readObjectNoData()}, {@code writeObject(ObjectOutputStream)}),
         * which returns null for a class that is not {@code Serializable}
         * and checks before the {@code setAccessible}: a private non-static
         * void method of that name and parameters.
         */
        SERIAL_PRIVATE_VOID_METHOD((member, h) -> member instanceof JMethod m && isReadWriteObject(m)
                && m.isPrivate() && !m.isStatic() && m.getReturnType().getName().equals("void")
                && isSubtype(h, "java.io.Serializable", m.getDeclaringClass())),
        /**
         * {@code ObjectStreamClass.getInheritableMethod}, called only with
         * {@code writeReplace} and {@code readResolve}, no parameters and
         * the return type {@code Object}, checked before the
         * {@code setAccessible} (the declaring class may be any superclass).
         */
        INHERITABLE_REPLACE_RESOLVE(method(OpenerSiteMembers::isReplaceResolve)),
        /**
         * {@code ReflectionFactory.getReplaceResolveForSerialization}, called
         * only with {@code writeReplace} and {@code readResolve}: no
         * parameters, return type {@code Object}, neither static nor
         * abstract, checked before the {@code setAccessible}.
         */
        REPLACE_RESOLVE_INSTANCE(method(m -> isReplaceResolve(m) && !m.isStatic() && !m.isAbstract())),
        /**
         * {@code ObjectStreamClass.getDeclaredSUID}, called only for a
         * {@code Serializable} class: its static final field
         * {@code serialVersionUID}.
         */
        SERIAL_VERSION_UID((member, h) -> member instanceof JField f && f.getName().equals("serialVersionUID")
                && f.isStatic() && f.isFinal() && isSubtype(h, "java.io.Serializable", f.getDeclaringClass())),
        /**
         * {@code ObjectStreamClass.getDeclaredSerialFields} and
         * {@code ReflectionFactory.serialPersistentFields}: the field
         * {@code serialPersistentFields}, private, static and final.
         */
        PRIVATE_SERIAL_PERSISTENT_FIELDS(field(f -> f.getName().equals("serialPersistentFields")
                && f.isPrivate() && f.isStatic() && f.isFinal())),
        /**
         * {@code SerializationMisdeclarationChecker.checkSerialPersistentFields}:
         * the field {@code serialPersistentFields}, static.
         */
        STATIC_SERIAL_PERSISTENT_FIELDS(field(f -> f.getName().equals("serialPersistentFields")
                && f.isStatic())),
        /**
         * {@code jdk.internal.event.JFRTracing.enable}: the field
         * {@code jfrTracing}.
         */
        JFR_TRACING_FIELD(field(f -> f.getName().equals("jfrTracing"))),
        /**
         * {@code EventControl.instantiateSettingControl}:
         * {@code getDeclaredConstructors()[0]}, a constructor.
         */
        CONSTRUCTOR(method(JMethod::isConstructor)),
        /**
         * {@code SerializedLambda.readResolve}:
         * {@code getDeclaredMethod("$deserializeLambda$", SerializedLambda.class)}.
         */
        DESERIALIZE_LAMBDA(method(m -> m.getName().equals("$deserializeLambda$") && m.getParamCount() == 1
                && m.getParamType(0).getName().equals("java.lang.invoke.SerializedLambda"))),
        /**
         * {@code Proxy$ProxyBuilder.build}:
         * {@code getConstructor(InvocationHandler.class)}, public.
         */
        PROXY_CONSTRUCTOR(method(m -> m.isConstructor() && m.isPublic() && m.getParamCount() == 1
                && m.getParamType(0).getName().equals("java.lang.reflect.InvocationHandler"))),
        /**
         * {@code Proxy.proxyClassLookup}:
         * {@code getDeclaredMethod("proxyClassLookup", MethodHandles.Lookup.class)}.
         */
        PROXY_CLASS_LOOKUP(method(m -> m.getName().equals("proxyClassLookup") && m.getParamCount() == 1
                && m.getParamType(0).getName().equals("java.lang.invoke.MethodHandles$Lookup")));

        private final BiPredicate<ClassMember, ClassHierarchy> test;

        Shape(BiPredicate<ClassMember, ClassHierarchy> test) {
            this.test = test;
        }

        @Override
        public boolean admits(ClassMember member, ClassHierarchy hierarchy) {
            return test.test(member, hierarchy);
        }

        private static BiPredicate<ClassMember, ClassHierarchy> method(Predicate<JMethod> test) {
            return (member, hierarchy) -> member instanceof JMethod m && test.test(m);
        }

        private static BiPredicate<ClassMember, ClassHierarchy> field(Predicate<JField> test) {
            return (member, hierarchy) -> member instanceof JField f && test.test(f);
        }
    }

    /**
     * The shape of a site whose lookup names one method or constructor by
     * class, name and parameter types: a method of that class, name and
     * parameter types, whatever its return type (the lookup does not read
     * it, and the class file of the declaring class is not pinned).
     */
    record Exact(String className, String name, List<String> paramTypes) implements MemberShape {

        /**
         * @param signature a method signature
         *                  ({@code <class: return name(params)>})
         * @return the shape of the methods of that class, name and
         * parameter types
         */
        static Exact of(String signature) {
            int colon = signature.indexOf(": ");
            int open = signature.indexOf('(');
            String params = signature.substring(open + 1, signature.lastIndexOf(')'));
            return new Exact(signature.substring(1, colon),
                    signature.substring(signature.lastIndexOf(' ', open) + 1, open),
                    params.isEmpty() ? List.of() : List.of(params.split(",")));
        }

        @Override
        public boolean admits(ClassMember member, ClassHierarchy hierarchy) {
            if (!(member instanceof JMethod m) || !m.getName().equals(name)
                    || m.getParamCount() != paramTypes.size()
                    || !m.getDeclaringClass().getName().equals(className)) {
                return false;
            }
            for (int i = 0; i < paramTypes.size(); i++) {
                if (!m.getParamType(i).getName().equals(paramTypes.get(i))) {
                    return false;
                }
            }
            return true;
        }
    }

    private static boolean isRecordClass(JClass clazz) {
        JClass superclass = clazz.getSuperClass();
        return superclass != null && superclass.getName().equals("java.lang.Record");
    }

    private static boolean isEnumClass(JClass clazz) {
        JClass superclass = clazz.getSuperClass();
        return Modifier.hasEnum(clazz.getModifiers())
                && superclass != null && superclass.getName().equals("java.lang.Enum");
    }

    /**
     * @return whether {@code clazz} is a subtype of the JRE type
     * {@code typeName} (false when that type is not in the world)
     */
    private static boolean isSubtype(ClassHierarchy hierarchy, String typeName, JClass clazz) {
        JClass type = hierarchy.getJREClass(typeName);
        return type != null && hierarchy.isSubclass(type, clazz);
    }

    /**
     * @return whether {@code m} is {@code writeObject(ObjectOutputStream)},
     * {@code readObject(ObjectInputStream)} or {@code readObjectNoData()}
     */
    private static boolean isReadWriteObject(JMethod m) {
        return switch (m.getName()) {
            case "writeObject" -> hasOneParam(m, "java.io.ObjectOutputStream");
            case "readObject" -> hasOneParam(m, "java.io.ObjectInputStream");
            case "readObjectNoData" -> m.getParamCount() == 0;
            default -> false;
        };
    }

    private static boolean hasOneParam(JMethod m, String typeName) {
        return m.getParamCount() == 1 && m.getParamType(0).getName().equals(typeName);
    }

    /**
     * @return whether {@code m} is {@code writeReplace()} or
     * {@code readResolve()} with the return type {@code Object}
     */
    private static boolean isReplaceResolve(JMethod m) {
        return (m.getName().equals("writeReplace") || m.getName().equals("readResolve"))
                && m.getParamCount() == 0 && m.getReturnType().getName().equals("java.lang.Object");
    }

    /**
     * A modelled site: the method with the {@code setAccessible} call, its
     * shape, the SHA-256 pins of the class files its shape rests on (its
     * own class first), by class name, and whether the shape rests on the
     * arguments of the method's callers.
     */
    record Site(String className, String subsignature, MemberShape shape, Map<String, Set<String>> pins,
                boolean callerBound) {

        Site(String className, String subsignature, MemberShape shape, Map<String, Set<String>> pins) {
            this(className, subsignature, shape, pins, false);
        }
    }

    private static final String CLASS_25 =
            "6eb54ed10d5e5afc264e91c5fafa6de364afe763d20b580156d2bb370ad1469c";

    private static final String SERVICE_LOADER_25 =
            "122409fb5cca666ec034aba25652438b9e81af954a60550b15d1d0f906bcef21";

    private static final String OBJECT_STREAM_CLASS_25 =
            "40eefae3f14734912f21b649d640e57aeb7ad056a6b3e012e04ee4c7b1316487";

    static final String OBJECT_STREAM_CLASS_17 =
            "caebc6a46237e7a6ffc8ca3c3bfd9ad46794324de1a32cb09d0b567f8b5e56b7";

    private static final String REFLECTION_FACTORY_25 =
            "40af16729e035092563740bba0ba7bcb46b73cb4793f454a6b42c9f18961f590";

    static final String REFLECTION_FACTORY_17 =
            "1f44db537bb5be08de4910c3d5b02a955925e2ba216d8f2c56778eb123835d69";

    /** The modelled sites. */
    static final List<Site> SITES = List.of(
            new Site("java.util.ServiceLoader",
                    "java.lang.reflect.Method findStaticProviderMethod(java.lang.Class)",
                    Shape.PROVIDER, Map.of("java.util.ServiceLoader", Set.of(SERVICE_LOADER_25),
                    "java.lang.Class", Set.of(CLASS_25),
                    "java.lang.System", Set.of("8d3327b151bd8c2f032ccb02239cf39abe348f18f30480053deb5fabcb784307"),
                    "java.lang.System$1", Set.of("761b5432645c67640ed7437352f2028144469cebd7956bdacc75717d6b51aa23"))),
            new Site("java.util.ServiceLoader",
                    "java.lang.reflect.Constructor getConstructor(java.lang.Class)",
                    Shape.PUBLIC_NO_ARG_CONSTRUCTOR, Map.of("java.util.ServiceLoader", Set.of(SERVICE_LOADER_25))),
            new Site("java.io.ObjectStreamClass",
                    "java.lang.reflect.Constructor getExternalizableConstructor(java.lang.Class)",
                    Shape.NO_ARG_CONSTRUCTOR,
                    Map.of("java.io.ObjectStreamClass", Set.of(OBJECT_STREAM_CLASS_25, OBJECT_STREAM_CLASS_17))),
            new Site("java.lang.Class",
                    "java.lang.Object[] getEnumConstantsShared()",
                    Shape.PUBLIC_NO_ARG_VALUES,
                    Map.of("java.lang.Class", Set.of(CLASS_25))),
            new Site("jdk.internal.reflect.ReflectionFactory",
                    "java.lang.reflect.Constructor newConstructorForExternalization(java.lang.Class)",
                    Shape.PUBLIC_NO_ARG_CONSTRUCTOR, Map.of("jdk.internal.reflect.ReflectionFactory",
                    Set.of(REFLECTION_FACTORY_25, REFLECTION_FACTORY_17))),
            new Site("java.util.ResourceBundle$Control",
                    "java.util.ResourceBundle newBundle0(java.lang.String,java.lang.String,java.lang.ClassLoader,boolean)",
                    Shape.PUBLIC_NO_ARG_CONSTRUCTOR,
                    Map.of("java.util.ResourceBundle$Control",
                            Set.of("31d1509c4a3fbc0dad875ca4d8cbf6acc5986d293a92ec86ba342716ab90a5af"))),
            new Site("java.util.ResourceBundle$ResourceBundleProviderHelper",
                    "java.util.ResourceBundle newResourceBundle(java.lang.Class)",
                    Shape.PUBLIC_NO_ARG_CONSTRUCTOR,
                    Map.of("java.util.ResourceBundle$ResourceBundleProviderHelper",
                            Set.of("6cf3a976f784f87c9405db4748e7b6ebf4b2e62bfb2a46bd1b1df162a0b091ee"))));

    private static final String PROXY_25 =
            "b492bb7477b29833c0851391f56fcecdb50d1008eb5d212d78dc752e5e57f17e";

    private static final String DIRECT_BUFFER_PARAMS =
            "int,long,java.io.FileDescriptor,java.lang.Runnable,boolean,java.lang.foreign.MemorySegment";

    private static final Map<String, Set<String>> NIO_UTIL_PINS = Map.of("sun.nio.ch.Util",
            Set.of("058aec7c41bd20344d75cc41a595c0295895b3e10ccd9f682ac3652c474a55b2"));

    private static final String OSC = "java.io.ObjectStreamClass";

    private static final String RF = "jdk.internal.reflect.ReflectionFactory";

    /**
     * The class files of {@code ObjectStreamClass} and of its nest member
     * {@code ObjectStreamClass$2}, which holds the constructor's calls in
     * JDK 17 (in JDK 25 the class itself does).
     */
    private static final Map<String, Set<String>> OSC_PINS = Map.of(
            OSC, Set.of(OBJECT_STREAM_CLASS_25, OBJECT_STREAM_CLASS_17),
            OSC + "$2", Set.of("cb3be45075cba96c0d130cf89e84dd4d652651996be333836cbb4a1022a97893",
                    "57c9407f4601d6bf0be446be42afa6d743a7117e9a1131ec5d412322e8a81b3b"));

    private static final Map<String, Set<String>> RF_PINS = Map.of(
            RF, Set.of(REFLECTION_FACTORY_25, REFLECTION_FACTORY_17));

    private static final String OSC_METHOD_LOOKUP =
            "(java.lang.Class,java.lang.String,java.lang.Class[],java.lang.Class)";

    /**
     * The sites of option {@code reflection-openers-site-members-wide}
     * (JDK 25.0.5 source; JDK 17.0.21 pins where the method has the same
     * source shape there).
     */
    static final List<Site> WIDE_SITES = List.of(
            new Site("sun.reflect.annotation.AnnotationSupport",
                    "java.lang.annotation.Annotation[] getValueArray(java.lang.annotation.Annotation)",
                    Shape.ANNOTATION_VALUE,
                    Map.of("sun.reflect.annotation.AnnotationSupport",
                            Set.of("8e7e546914b7f8438c6bb6ea9a897b29eebedb920c4001abf8bb2eb81bbb02b5"),
                            "sun.reflect.annotation.AnnotationType",
                            Set.of("5faecda0229a0d7e63edeab6373fa5f6a376eaa5589c7cde8fa676437710a888"),
                            RF, Set.of(REFLECTION_FACTORY_25))),
            new Site(OSC, "java.lang.invoke.MethodHandle canonicalRecordCtr(java.lang.Class)",
                    Shape.RECORD_CONSTRUCTOR,
                    Map.of(OSC, Set.of(OBJECT_STREAM_CLASS_25), "java.lang.Class", Set.of(CLASS_25))),
            new Site(OSC, "java.lang.reflect.Constructor getExternalizableConstructor(java.lang.Class)",
                    Shape.EXTERNALIZABLE_NO_ARG_CONSTRUCTOR, OSC_PINS, true),
            new Site(OSC, "java.lang.reflect.Method getPrivateMethod" + OSC_METHOD_LOOKUP,
                    Shape.SERIAL_PRIVATE_METHOD, OSC_PINS, true),
            new Site(OSC, "java.lang.reflect.Method getInheritableMethod" + OSC_METHOD_LOOKUP,
                    Shape.INHERITABLE_REPLACE_RESOLVE, OSC_PINS, true),
            new Site(OSC, "java.lang.Long getDeclaredSUID(java.lang.Class)",
                    Shape.SERIAL_VERSION_UID, OSC_PINS, true),
            new Site(OSC, "java.io.ObjectStreamField[] getDeclaredSerialFields(java.lang.Class)",
                    Shape.PRIVATE_SERIAL_PERSISTENT_FIELDS,
                    Map.of(OSC, Set.of(OBJECT_STREAM_CLASS_25, OBJECT_STREAM_CLASS_17))),
            new Site("java.io.SerializationMisdeclarationChecker", "void checkSerialPersistentFields(java.lang.Class)",
                    Shape.STATIC_SERIAL_PERSISTENT_FIELDS, Map.of("java.io.SerializationMisdeclarationChecker",
                    Set.of("eb9d2f4931382457adcf871d470b3c6f34e2a16a2dd95e91afe2de9ab30b1b61"))),
            new Site(RF, "java.lang.reflect.Constructor newConstructorForExternalization(java.lang.Class)",
                    Shape.EXTERNALIZABLE_PUBLIC_NO_ARG_CONSTRUCTOR, RF_PINS),
            new Site(RF, "java.lang.invoke.MethodHandle findReadWriteObjectForSerialization"
                    + "(java.lang.Class,java.lang.String,java.lang.Class)",
                    Shape.SERIAL_PRIVATE_VOID_METHOD, Map.of(RF, Set.of(REFLECTION_FACTORY_25)), true),
            new Site(RF, "java.lang.invoke.MethodHandle getReplaceResolveForSerialization"
                    + "(java.lang.Class,java.lang.String)",
                    Shape.REPLACE_RESOLVE_INSTANCE, RF_PINS, true),
            new Site(RF, "java.lang.reflect.Constructor newOptionalDataExceptionForSerialization()",
                    Exact.of("<java.io.OptionalDataException: void <init>(boolean)>"), RF_PINS),
            new Site(RF, "boolean hasStaticInitializerForSerialization(java.lang.Class)",
                    Exact.of("<java.io.ObjectStreamClass: boolean hasStaticInitializer(java.lang.Class)>"), RF_PINS),
            new Site(RF, "java.io.ObjectStreamField[] serialPersistentFields(java.lang.Class)",
                    Shape.PRIVATE_SERIAL_PERSISTENT_FIELDS, Map.of(RF, Set.of(REFLECTION_FACTORY_25))),
            new Site("java.lang.Class", "java.lang.Object[] getEnumConstantsShared()",
                    Shape.ENUM_VALUES, Map.of("java.lang.Class", Set.of(CLASS_25),
                    "java.lang.Enum", Set.of("8bb09758ff6317022ff6fd49c480daaebeb6593086b26d43b2b4aec7f8131dc5"),
                    "java.lang.Object", Set.of("eb2adadee4f1c3d3a889c18700b370a076dc00c5fe5be4ae58a9932e6cd66da7"))),
            new Site("java.lang.Class", "java.lang.Object newInstance()",
                    Shape.NO_ARG_CONSTRUCTOR,
                    Map.of("java.lang.Class", Set.of(CLASS_25), RF, Set.of(REFLECTION_FACTORY_25))),
            new Site("jdk.internal.event.JFRTracing", "void enable(java.lang.Class)",
                    Shape.JFR_TRACING_FIELD, Map.of("jdk.internal.event.JFRTracing",
                    Set.of("cb659384eee0555c7f051143182f5035d3aedfef2d822d50d368d3f65787c825"))),
            new Site("sun.nio.ch.Util", "void initDBBConstructor()",
                    Exact.of("<java.nio.DirectByteBuffer: void <init>(" + DIRECT_BUFFER_PARAMS + ")>"), NIO_UTIL_PINS),
            new Site("sun.nio.ch.Util", "void initDBBRConstructor()",
                    Exact.of("<java.nio.DirectByteBufferR: void <init>(" + DIRECT_BUFFER_PARAMS + ")>"), NIO_UTIL_PINS),
            new Site("java.lang.invoke.SerializedLambda", "java.lang.Object readResolve()",
                    Shape.DESERIALIZE_LAMBDA, Map.of("java.lang.invoke.SerializedLambda",
                    Set.of("6b5bd311ec56185ca768b02f2a66c8cd904e02d6218524d90d39f8bee886ce00"))),
            new Site("java.lang.reflect.Proxy$ProxyBuilder", "java.lang.reflect.Constructor build()",
                    Shape.PROXY_CONSTRUCTOR, Map.of("java.lang.reflect.Proxy$ProxyBuilder",
                    Set.of("83750e13e579d1e1c9a3100d84dbbdaa40af7ed41801cd0d50a487d7bd44b0b1"),
                    "java.lang.reflect.Proxy", Set.of(PROXY_25))),
            new Site("java.lang.reflect.Proxy", "java.lang.invoke.MethodHandles$Lookup proxyClassLookup"
                    + "(java.lang.invoke.MethodHandles$Lookup,java.lang.Class)",
                    Shape.PROXY_CLASS_LOOKUP, Map.of("java.lang.reflect.Proxy", Set.of(PROXY_25))),
            new Site("sun.nio.ch.DatagramChannelImpl$AbstractSelectableChannels", "void <clinit>()",
                    Exact.of("<java.nio.channels.spi.AbstractSelectableChannel: void forEach(java.util.function.Consumer)>"),
                    Map.of("sun.nio.ch.DatagramChannelImpl$AbstractSelectableChannels",
                            Set.of("7e0d691117960717e1d10964ecb022751e349423dcae8fc899f8d0f753f1642b"))),
            new Site("sun.reflect.misc.MethodUtil$1", "java.lang.reflect.Method run()",
                    Exact.of("<sun.reflect.misc.Trampoline: java.lang.Object invoke(java.lang.reflect.Method,"
                            + "java.lang.Object,java.lang.Object[])>"),
                    Map.of("sun.reflect.misc.MethodUtil$1",
                            Set.of("77348077f72ee9dfe9b0e9a22884fe84c402bd55bd7429cfde8778431c8b9baf"),
                            "sun.reflect.misc.MethodUtil",
                            Set.of("44fb35c4d7501fb83b8004c2a64dab8561cfe7166e87c99f2fb0c03b91375f89"))),
            new Site("jdk.jfr.internal.EventControl",
                    "jdk.jfr.SettingControl instantiateSettingControl(java.lang.Class)",
                    Shape.CONSTRUCTOR, Map.of("jdk.jfr.internal.EventControl",
                    Set.of("26615a422c27101df460c3d8fcd62c965f9503b0643f45a688a86ad4933e157d"))));

    /**
     * @return the sites of {@link #SITES} when {@code base}, then those of
     * {@link #WIDE_SITES} when {@code wide} (a later site of the same method
     * replaces an earlier one where it applies)
     */
    static List<Site> sites(boolean base, boolean wide) {
        List<Site> sites = new ArrayList<>();
        if (base) {
            sites.addAll(SITES);
        }
        if (wide) {
            sites.addAll(WIDE_SITES);
        }
        return sites;
    }

    /**
     * The {@code setAccessible} call of an applied site, with its shape and
     * the members it was not let open (counted per handler call, so a member
     * may count more than once).
     */
    static final class Applied {

        private final Invoke call;

        private final MemberShape shape;

        private final ClassHierarchy hierarchy;

        private long dropped;

        private Applied(Invoke call, MemberShape shape, ClassHierarchy hierarchy) {
            this.call = call;
            this.shape = shape;
            this.hierarchy = hierarchy;
        }

        /**
         * @return whether {@code member} may be made accessible here; a
         * member that may not is counted
         */
        boolean admits(ClassMember member) {
            if (shape.admits(member, hierarchy)) {
                return true;
            }
            dropped++;
            return false;
        }
    }

    /** The applied site of each {@code setAccessible} call. */
    private final Map<Invoke, Applied> applied;

    private OpenerSiteMembers(Map<Invoke, Applied> applied) {
        this.applied = applied;
    }

    /**
     * @param currentJre whether the world reads the JDK the analysis runs on
     * @return the rule over the sites of {@link #SITES} that apply, or
     * {@code null} (logged) when none applies
     */
    static @Nullable OpenerSiteMembers of(ClassHierarchy hierarchy, boolean currentJre) {
        return of(hierarchy, currentJre, true, false);
    }

    /**
     * @param base     whether the sites of {@link #SITES} are modelled
     * @param wide     whether the sites of {@link #WIDE_SITES} are modelled
     * @return the rule over those of the sites that apply, or {@code null}
     * (logged) when none applies
     */
    static @Nullable OpenerSiteMembers of(ClassHierarchy hierarchy, boolean currentJre,
                                         boolean base, boolean wide) {
        return of(hierarchy, currentJre, sites(base, wide), OpenerSiteMembers::sha256OfCurrentJre);
    }

    /**
     * {@link #of(ClassHierarchy, boolean)} over {@code sites}, with
     * {@code digest} giving the SHA-256 of a class file by class name (or
     * {@code null} when it cannot be read).
     */
    static @Nullable OpenerSiteMembers of(ClassHierarchy hierarchy, boolean currentJre,
                                         List<Site> sites,
                                         Function<String, @Nullable String> digest) {
        if (!currentJre) {
            logger.info("Reflection openers site members: stands down,"
                    + " the world does not read the JDK the analysis runs on");
            return null;
        }
        Map<Invoke, Applied> applied = Maps.newLinkedHashMap();
        for (Site site : sites) {
            String reason = apply(hierarchy, site, digest, applied);
            if (reason != null) {
                logger.info("Reflection openers site members: {}#{} not applied, {}",
                        site.className(), site.subsignature(), reason);
            }
        }
        if (applied.isEmpty()) {
            logger.info("Reflection openers site members: stands down, no site applies");
            return null;
        }
        logger.info("Reflection openers site members: on at {} sites", applied.size());
        return new OpenerSiteMembers(applied);
    }

    /**
     * Adds the {@code setAccessible} call of {@code site} to {@code applied}.
     *
     * @return why the site does not apply, or {@code null} when it does
     */
    private static @Nullable String apply(ClassHierarchy hierarchy, Site site,
                                          Function<String, @Nullable String> digest,
                                          Map<Invoke, Applied> applied) {
        JClass clazz = hierarchy.getJREClass(site.className());
        if (clazz == null) {
            return "the class is not in the world";
        }
        for (Map.Entry<String, Set<String>> pin : site.pins().entrySet()) {
            String sha = digest.apply(pin.getKey());
            if (sha == null) {
                return "the class file of " + pin.getKey() + " cannot be read";
            }
            if (!pin.getValue().contains(sha)) {
                return "the class file of " + pin.getKey() + " differs from every pin (" + sha + ")";
            }
        }
        JMethod method = clazz.getDeclaredMethod(Subsignature.get(site.subsignature()));
        if (method == null || method.isAbstract() || method.isNative()) {
            return "the method is not in the class";
        }
        List<Invoke> calls = method.getIR().invokes(false)
                .filter(OpenerSiteMembers::isSetAccessible)
                .toList();
        if (calls.size() != 1) {
            return calls.size() + " setAccessible(boolean) calls, not one";
        }
        if (site.callerBound()) {
            String reason = callersOutsidePins(hierarchy, method, site);
            if (reason != null) {
                return reason;
            }
        }
        applied.put(calls.get(0), new Applied(calls.get(0), site.shape(), hierarchy));
        return null;
    }

    /**
     * For a site whose shape rests on the arguments of its method's callers:
     * the method must be private, so only its nest calls it (the class
     * itself and the classes named after it with a {@code $}), and every
     * class of the nest in the world that calls it, or names it in a method
     * handle (a constant or a bootstrap argument of an invokedynamic, such
     * as a method reference), must be pinned.
     *
     * @return why the callers are not all pinned, or {@code null} when they
     * are
     */
    private static @Nullable String callersOutsidePins(ClassHierarchy hierarchy, JMethod method, Site site) {
        if (!method.isPrivate()) {
            return "the method is not private";
        }
        String host = site.className();
        String nested = host + "$";
        List<JClass> nest = hierarchy.allClasses()
                .filter(c -> c.getName().equals(host) || c.getName().startsWith(nested))
                .toList();
        for (JClass member : nest) {
            if (site.pins().containsKey(member.getName())) {
                continue;
            }
            for (JMethod caller : member.getDeclaredMethods()) {
                if (!caller.isAbstract() && !caller.isNative()
                        && caller.getIR().stmts().anyMatch(s -> refersTo(s, method))) {
                    return caller + " calls or names the method, its class file is not pinned";
                }
            }
        }
        return null;
    }

    /**
     * @return whether {@code stmt} calls {@code method}, or holds a method
     * handle of it (a constant, or a bootstrap argument of an invokedynamic)
     */
    private static boolean refersTo(Stmt stmt, JMethod method) {
        if (stmt instanceof AssignLiteral assign) {
            return isHandleOf(assign.getRValue(), method);
        }
        if (!(stmt instanceof Invoke invoke)) {
            return false;
        }
        if (invoke.getInvokeExp() instanceof InvokeDynamic indy) {
            return isHandleOf(indy.getBootstrapMethodHandle(), method)
                    || indy.getBootstrapArgs().stream().anyMatch(arg -> isHandleOf(arg, method));
        }
        return isRefTo(invoke.getMethodRef(), method);
    }

    private static boolean isHandleOf(Literal literal, JMethod method) {
        return literal instanceof MethodHandle handle && handle.isMethodRef()
                && isRefTo(handle.getMethodRef(), method);
    }

    private static boolean isRefTo(MethodRef ref, JMethod method) {
        return ref.getDeclaringClass() == method.getDeclaringClass()
                && ref.getSubsignature().equals(method.getSubsignature());
    }

    private static boolean isSetAccessible(Invoke invoke) {
        return invoke.getMethodRef().getName().equals("setAccessible")
                && invoke.getMethodRef().getSubsignature().toString().equals("void setAccessible(boolean)")
                && invoke.getMethodRef().getDeclaringClass().getName().startsWith("java.lang.reflect.");
    }

    /**
     * @return the applied site whose {@code setAccessible} call is
     * {@code invoke}, or {@code null} when there is none
     */
    @Nullable Applied siteOf(Invoke invoke) {
        return applied.get(invoke);
    }

    /**
     * Logs the members each applied site was not let open.
     */
    void log() {
        for (Applied site : applied.values()) {
            logger.info("Reflection openers site members: not let open {} at {} {}",
                    site.dropped, site.call.getContainer(), site.call);
        }
    }

    /**
     * @return the SHA-256 of the class file of {@code className} in
     * {@code java.base} of the JDK the analysis runs on, else in the module
     * of the image that has its package, or {@code null} when it cannot be
     * read
     */
    static @Nullable String sha256OfCurrentJre(String className) {
        String file = className.replace('.', '/') + ".class";
        try {
            FileSystem jrt = FileSystems.getFileSystem(URI.create("jrt:/"));
            Path path = jrt.getPath("/modules/java.base/" + file);
            int dot = className.lastIndexOf('.');
            Path packageDir = jrt.getPath("/packages/" + (dot < 0 ? "" : className.substring(0, dot)));
            if (!Files.exists(path) && dot > 0 && Files.isDirectory(packageDir)) {
                // /packages/<package>/<module> names the module of the package
                try (Stream<Path> modules = Files.list(packageDir)) {
                    for (Path module : modules.toList()) {
                        Path candidate = jrt.getPath("/modules/" + module.getFileName() + "/" + file);
                        if (Files.exists(candidate)) {
                            path = candidate;
                            break;
                        }
                    }
                }
            }
            return RelayHoldersOwnNew.sha256(Files.readAllBytes(path));
        } catch (IOException e) {
            logger.info("Reflection openers site members: {} cannot be read from jrt:/: {}",
                    className, e.getMessage());
            return null;
        }
    }
}
