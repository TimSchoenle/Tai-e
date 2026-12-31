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
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.config.JdkImage;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassMember;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.DirectoryStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.function.Predicate;

/**
 * Option {@code reflection-mbean-interface-methods}: the Method parameter of
 * {@code com.sun.jmx.mbeanserver.StandardMBeanIntrospector#invokeM2} and the
 * Method parameter of the {@code ConvertingMethod} constructor, the only
 * value its private final field {@code method} is set to, keep of the member
 * objects only those that denote a public method declared by an interface.
 * Any other object (a lazy member placeholder, a Method the analysis made
 * without a member) is kept. The MXBean path's {@code invokeM2} takes a
 * {@code ConvertingMethod} and calls {@code MethodUtil.invoke} with that
 * field.
 * <p>
 * Basis: the bytecode of the package {@code com.sun.jmx.mbeanserver} of JDK
 * 25.0.5 and 17.0.21 (s120 fx70, fx74). {@code StandardMBeanIntrospector}'s
 * {@code invokeM2(Method, ..)} is called only by its bridge, which is called
 * only by {@code MBeanIntrospector.invokeM} and {@code invokeSetter} with a
 * value of {@code PerInterface}'s private final maps; the
 * {@code ConvertingMethod} constructor is private and called only by
 * {@code from}, which only {@code MXBeanIntrospector.mFrom} calls. Every
 * value that reaches them comes from {@code MBeanAnalyzer.initMaps}, which
 * reads {@code Class.getMethods()} of a type the {@code MBeanAnalyzer}
 * constructor checked to be an interface. {@code getMethods()} of an
 * interface returns only public methods declared by that interface or its
 * superinterfaces. The members involved are private or package-private in a
 * package that {@code java.management} does not export, and owner premise
 * S120-P10 excludes writes of the package's private fields by any other
 * code: "No code writes the private fields of the classes of package
 * com.sun.jmx.mbeanserver (java.management) except that package's own
 * bytecode: no reflective Field.set after an --add-opens or
 * Instrumentation.redefineModule opening the package, no MethodHandle/VarHandle
 * setter, no sun.misc.Unsafe or jdk.internal.misc.Unsafe put."
 * <p>
 * Stands down, with one log line naming the reason, unless the world reads
 * the JDK image the world reads, the class files of the package there have
 * one set of the SHA-256 pins of {@link #PINS} (seven named classes and the
 * digest of the whole package, whose every call site the proof reads), and
 * the IR of the two methods has the pinned shape: {@code invokeM2} passes
 * its unassigned Method parameter to its one {@code MethodUtil.invoke}, and
 * the constructor stores its unassigned parameter into {@code method}, the
 * only store of that field in the class.
 */
final class MBeanInterfaceMethods implements Plugin {

    private static final Logger logger = LoggerFactory.getLogger(MBeanInterfaceMethods.class);

    static final String OPTION = "reflection-mbean-interface-methods";

    static final String PACKAGE = "com.sun.jmx.mbeanserver";

    static final String STANDARD = PACKAGE + ".StandardMBeanIntrospector";

    static final String CONVERTING = PACKAGE + ".ConvertingMethod";

    static final String INVOKE_M2 = "java.lang.Object invokeM2(java.lang.reflect.Method,"
            + "java.lang.Object,java.lang.Object[],java.lang.Object)";

    static final String CONSTRUCTOR = "void <init>(java.lang.reflect.Method)";

    static final String FIELD = "method";

    /** The pin key of the digest of every class file of the package. */
    static final String PACKAGE_DIGEST = "package";

    /**
     * The SHA-256 pins by simple class name (and {@link #PACKAGE_DIGEST}:
     * the SHA-256 of the lines {@code "<file name> <sha256>\n"} of every
     * class file of the package, sorted by file name), one map per JDK
     * build: 25.0.5, 17.0.21.
     */
    static final List<Map<String, String>> PINS = List.of(
            Map.of("MBeanAnalyzer", "72f859875ab5f91d4ec42e0f71f597d48d865447e522267c3b6b59c5912eef54",
                    "MBeanIntrospector", "c7399429b61485e9700aee1195fe1c2e27376c13cb1845f0da5cfce39b282ed7",
                    "PerInterface", "11e68e328a9d0785213d363d3642cda3df9cc4e6c602b2d01eb1959e700e39d4",
                    "StandardMBeanIntrospector", "0f207d48baafca504f56dd96a8f619fccfd3ad9e9de3909c7082ea5a852603f2",
                    "MXBeanIntrospector", "c316a6f5b4d1703c690d087f67a5ad41735b772c10c346115d4a1fa05267b3a2",
                    "ConvertingMethod", "5b9d509551ed0f7b4936967060499307eb696f8ea75b7b7207d6b9fb7308d40a",
                    "MXBeanProxy", "fb739526f4e2de8aaafae781c06c6b3e7be54f8de723f4709a4236e6009d4366",
                    PACKAGE_DIGEST, "a265e612dd12e73f48fe85bfd3f781f4f44278265721256b92007aef9274f73c"),
            Map.of("MBeanAnalyzer", "eea1370cd3b149d495beaa03e4246722bedd16fe3784a3cc16e55e032a609ded",
                    "MBeanIntrospector", "937e8dbf95d98a3c3127f7bf94de10f5f6b752f0dd90a4ecb45e0575508cab31",
                    "PerInterface", "013e241d015de15485c159de0b92f3d3f19892684dfcffc1570406090ae6b192",
                    "StandardMBeanIntrospector", "edbd82cba5e68831fcc0161d423b245f9728e06f306cd8ba9ed50c33d0750c71",
                    "MXBeanIntrospector", "836cf07fa875fa7ade4ab2c7151d1803995fecbac6e13e986c4437578c20e522",
                    "ConvertingMethod", "d5ea06f1773d4df1e83ad621d587f0d9b08eca30f7efdf5a2306c4234e92535e",
                    "MXBeanProxy", "836e707e81fc1b75422e05710328ef661dc5f3f85f4e2ac82a90db1015129b41",
                    PACKAGE_DIGEST, "1beba35156a6a316aad43dc8e057a8dfd98044cf9d24dcdc971369d43d060057"));

    private static final String PACKAGE_DIR = "/modules/java.management/"
            + PACKAGE.replace('.', '/');

    private final Solver solver;

    /** One filter for all contexts of each method, which tells what it refuses. */
    private final Map<JMethod, Predicate<CSObj>> filters;

    private final JMethod invokeM2;

    private final JMethod constructor;

    private MBeanInterfaceMethods(Solver solver, JMethod invokeM2, JMethod constructor) {
        this.solver = solver;
        this.invokeM2 = invokeM2;
        this.constructor = constructor;
        this.filters = Map.of(invokeM2, telling(invokeM2), constructor, telling(constructor));
    }

    private Predicate<CSObj> telling(JMethod method) {
        LeftOut leftOut = solver.getLeftOut();
        return obj -> {
            if (keeps(obj)) {
                return true;
            }
            leftOut.add(OPTION, method, 0, obj.getObject().getAllocation());
            return false;
        };
    }

    /**
     * Reads the option.
     *
     * @return the rule, or {@code null} when the option is off or the rule
     * stands down (logged)
     */
    static @Nullable MBeanInterfaceMethods forSolver(Solver solver) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        return of(solver, JdkImage.isReadBy(World.get().getOptions()), PINS);
    }

    /**
     * @param readsImage whether the world reads a JDK image
     * @param pins       the pin maps, as {@link #PINS}
     * @return the rule, or {@code null} when it stands down (logged with its
     * reason)
     */
    static @Nullable MBeanInterfaceMethods of(Solver solver, boolean readsImage,
                                              List<Map<String, String>> pins) {
        ClassHierarchy hierarchy = solver.getHierarchy();
        String reason = standDownReason(hierarchy, readsImage, pins);
        if (reason != null) {
            logger.info("{} stands down: {}", OPTION, reason);
            return null;
        }
        JMethod invokeM2 = method(hierarchy, STANDARD, INVOKE_M2);
        JMethod constructor = method(hierarchy, CONVERTING, CONSTRUCTOR);
        if (invokeM2 == null || constructor == null) {
            // standDownReason found both
            throw new IllegalStateException(OPTION + ": a filtered method vanished");
        }
        logger.info("{}: on, the Method parameter of {} and {} keeps of the member objects only"
                + " public methods declared by an interface", OPTION, invokeM2, constructor);
        return new MBeanInterfaceMethods(solver, invokeM2, constructor);
    }

    /**
     * @return why the rule stands down (the text of its log line), or
     * {@code null} when it is on
     */
    static @Nullable String standDownReason(ClassHierarchy hierarchy, boolean readsImage,
                                           List<Map<String, String>> pins) {
        if (!readsImage) {
            return "the world reads no JDK image";
        }
        Map<String, String> digests;
        try {
            digests = digestsInImage(pins.isEmpty() ? List.of() : List.copyOf(pins.get(0).keySet()));
        } catch (IOException e) {
            return PACKAGE + " cannot be read from the JDK image: " + e.getMessage();
        }
        if (!pins.contains(digests)) {
            return "the class files differ from every pin " + digests;
        }
        JMethod invokeM2 = method(hierarchy, STANDARD, INVOKE_M2);
        if (invokeM2 == null || !RelayIr.hasBody(invokeM2) || !passesParameterToUtil(invokeM2)) {
            return STANDARD + "#invokeM2(Method, ..) is absent or does not pass its unassigned"
                    + " parameter 0 to its one MethodUtil.invoke";
        }
        JMethod constructor = method(hierarchy, CONVERTING, CONSTRUCTOR);
        if (constructor == null || !RelayIr.hasBody(constructor) || !storesOnlyParameter(constructor)) {
            return CONVERTING + "'s constructor is absent or its unassigned parameter 0 is not"
                    + " the only value stored into " + FIELD;
        }
        return null;
    }

    /**
     * @param names the simple class names to pin, and {@link #PACKAGE_DIGEST}
     * @return the SHA-256 of each named class file of the package in the JDK
     * image the world reads, and under {@link #PACKAGE_DIGEST} the digest of
     * every class file of the package
     */
    static Map<String, String> digestsInImage(List<String> names) throws IOException {
        Path dir = JdkImage.ofWorld().getPath(PACKAGE_DIR);
        Map<String, String> files = Maps.newOrderedMap();
        try (DirectoryStream<Path> classes = Files.newDirectoryStream(dir, "*.class")) {
            for (Path file : classes) {
                files.put(String.valueOf(file.getFileName()),
                        RelayHoldersOwnNew.sha256(Files.readAllBytes(file)));
            }
        }
        StringBuilder lines = new StringBuilder();
        files.forEach((name, digest) -> lines.append(name).append(' ').append(digest).append('\n'));
        Map<String, String> digests = Maps.newOrderedMap();
        for (String name : names) {
            digests.put(name, PACKAGE_DIGEST.equals(name)
                    ? RelayHoldersOwnNew.sha256(lines.toString().getBytes(StandardCharsets.UTF_8))
                    : String.valueOf(files.get(name + ".class")));
        }
        return digests;
    }

    private static @Nullable JMethod method(ClassHierarchy hierarchy, String className, String subsignature) {
        JClass c = hierarchy.getJREClass(className);
        return c == null ? null : c.getDeclaredMethod(Subsignature.get(subsignature));
    }

    /**
     * @return whether {@code invokeM2} never assigns its parameter 0 and
     * passes it as argument 0 of its one {@code MethodUtil.invoke}
     */
    private static boolean passesParameterToUtil(JMethod invokeM2) {
        IR ir = invokeM2.getIR();
        Var m = ir.getParam(0);
        if (!RelayIr.definitions(ir, m).isEmpty()) {
            return false;
        }
        List<Invoke> calls = RelayIr.calls(ir, MethodUtilRelay.UTIL, "invoke");
        return calls.size() == 1 && calls.get(0).getInvokeExp().getArgCount() == 3
                && calls.get(0).getInvokeExp().getArg(0) == m;
    }

    /**
     * @return whether the constructor never assigns its parameter 0 and
     * stores it into {@code method}, and no other statement of a method of
     * its class stores into that field
     */
    private static boolean storesOnlyParameter(JMethod constructor) {
        JClass converting = constructor.getDeclaringClass();
        JField field = converting.getDeclaredField(FIELD);
        if (field == null) {
            return false;
        }
        Var m = constructor.getIR().getParam(0);
        if (!RelayIr.definitions(constructor.getIR(), m).isEmpty()) {
            return false;
        }
        int stores = 0;
        for (JMethod method : converting.getDeclaredMethods()) {
            if (!RelayIr.hasBody(method)) {
                continue;
            }
            for (Stmt stmt : method.getIR().getStmts()) {
                if (stmt instanceof StoreField store && RelayIr.isField(store.getFieldRef(), field)) {
                    if (method != constructor || store.getRValue() != m) {
                        return false;
                    }
                    stores++;
                }
            }
        }
        return stores == 1;
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        JMethod method = csMethod.getMethod();
        if (method == invokeM2 || method == constructor) {
            solver.addPointerFilter(solver.getCSManager().getCSVar(
                    csMethod.getContext(), method.getIR().getParam(0)), filters.get(method));
        }
    }

    /**
     * @return whether the filtered parameters keep {@code obj}: any object
     * that is not a member object, and a member object of a public method
     * declared by an interface
     */
    static boolean keeps(CSObj obj) {
        Object alloc = obj.getObject().getAllocation();
        if (!(alloc instanceof ClassMember)) {
            return true;
        }
        return alloc instanceof JMethod method && !method.isConstructor() && method.isPublic()
                && method.getDeclaringClass().isInterface();
    }
}
