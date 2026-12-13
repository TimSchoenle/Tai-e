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
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Sets;

import java.util.Set;

/**
 * The calls of the methods that make a Field object accessible whose caller
 * class the handlers of {@link ReflectiveActionModel} do not see (option
 * {@code reflection-encapsulated-fields-jdk-rules}): a call edge to
 * {@code AccessibleObject.setAccessible} (both), {@code trySetAccessible} or
 * {@code Field.setAccessible} from anything but a call statement of one of
 * them, such as a reflective call, a method handle or a method reference.
 * The JDK takes the caller class from the frame that calls the method, which
 * such an edge does not name. A reflective call ({@code Method.invoke}) in a
 * class outside the JDK has that class or a hidden class in its package as
 * caller, which may make accessible at most what the class may
 * ({@link EncapsulatedFields#openAllBy}); any other such call opens every
 * field. Under option {@code reflection-openers-reflective-receivers} a
 * reflective edge to an instance opener is left to {@link ReceiverOpeners},
 * which opens its receivers.
 * <p>
 * {@code AccessibleObject.setAccessible0}, the only writer of
 * {@code override} (JDK 25 source), is package-private and called only by
 * these four methods.
 */
final class UnseenFieldOpeners implements Plugin {

    private static final Logger logger = LoggerFactory.getLogger(UnseenFieldOpeners.class);

    private static final String ACCESSIBLE_OBJECT = "java.lang.reflect.AccessibleObject";

    private static final String FIELD = "java.lang.reflect.Field";

    private static final String METHOD = "java.lang.reflect.Method";

    private static final String CONSTRUCTOR = "java.lang.reflect.Constructor";

    private final @Nullable EncapsulatedFields fields;

    /**
     * The check of option {@code reflection-encapsulated-methods:jdk-rules},
     * or {@code null} when it is off.
     */
    private final @Nullable EncapsulatedMethods methods;

    /** How {@link ReflectiveActionModel} tells a JDK opener. */
    private final ReflectiveActionModel model;

    /**
     * The rule of option {@code reflection-openers-reflective-receivers},
     * or {@code null} when it is off: a reflective edge to one of its
     * methods opens its receivers there ({@link ReceiverOpeners}).
     */
    private final @Nullable ReceiverOpeners receivers;

    /** The methods that make a Field object accessible. */
    private final Set<JMethod> openers;

    /** The methods that make a Method or Constructor object accessible. */
    private final Set<JMethod> methodOpeners;

    private UnseenFieldOpeners(@Nullable EncapsulatedFields fields,
                               @Nullable EncapsulatedMethods methods,
                               ReflectiveActionModel model,
                               Set<JMethod> openers, Set<JMethod> methodOpeners,
                               @Nullable ReceiverOpeners receivers) {
        this.fields = fields;
        this.methods = methods;
        this.model = model;
        this.openers = openers;
        this.methodOpeners = methodOpeners;
        this.receivers = receivers;
    }

    /**
     * @param fields  the field check in its jdk-rules mode, or {@code null}
     * @param methods the method check, or {@code null}
     * @param receivers the rule of option
     *                  {@code reflection-openers-reflective-receivers}, or
     *                  {@code null}
     * @return the plugin for the checks, with the opening methods of the
     * analysed JDK that exist
     */
    static UnseenFieldOpeners of(ClassHierarchy hierarchy, @Nullable EncapsulatedFields fields,
                                 @Nullable EncapsulatedMethods methods,
                                 ReflectiveActionModel model,
                                 @Nullable ReceiverOpeners receivers) {
        Set<JMethod> common = Sets.newSet();
        add(common, hierarchy.getJREClass(ACCESSIBLE_OBJECT), "void setAccessible(boolean)");
        add(common, hierarchy.getJREClass(ACCESSIBLE_OBJECT),
                "void setAccessible(java.lang.reflect.AccessibleObject[],boolean)");
        add(common, hierarchy.getJREClass(ACCESSIBLE_OBJECT), "boolean trySetAccessible()");
        Set<JMethod> openers = Sets.newSet(common);
        add(openers, hierarchy.getJREClass(FIELD), "void setAccessible(boolean)");
        Set<JMethod> methodOpeners = Sets.newSet(common);
        add(methodOpeners, hierarchy.getJREClass(METHOD), "void setAccessible(boolean)");
        add(methodOpeners, hierarchy.getJREClass(CONSTRUCTOR), "void setAccessible(boolean)");
        return new UnseenFieldOpeners(fields, methods, model,
                fields == null ? Set.of() : Set.copyOf(openers),
                methods == null ? Set.of() : Set.copyOf(methodOpeners), receivers);
    }

    private static void add(Set<JMethod> openers, @Nullable JClass clazz, String subsignature) {
        if (clazz != null) {
            JMethod method = clazz.getDeclaredMethod(
                    Subsignature.get(subsignature));
            if (method != null) {
                openers.add(method);
            }
        }
    }

    @Override
    public void onFinish() {
        EncapsulatedMethods check = methods;
        if (check != null) {
            logger.info("Encapsulated methods: {} opened one by one, every method opened: {},"
                    + " {} still wait", check.openedCount(), check.isAllOpen(), check.waitingCount());
            if (check.shapeAdmittedCount() > 0) {
                logger.info("Encapsulated methods: {} admitted by an opened shape", check.shapeAdmittedCount());
            }
        }
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        JMethod callee = edge.getCallee().getMethod();
        EncapsulatedFields fieldCheck = openers.contains(callee) ? this.fields : null;
        EncapsulatedMethods methodCheck = methodOpeners.contains(callee) ? this.methods : null;
        if (fieldCheck == null && methodCheck == null) {
            return;
        }
        Invoke site = edge.getCallSite().getCallSite();
        JMethod ref = site.isDynamic() ? null : site.getMethodRef().resolveNullable();
        if (edge.getKind() != CallKind.OTHER && ref != null
                && (openers.contains(ref) || methodOpeners.contains(ref))) {
            // a call statement: the handlers take its caller
            return;
        }
        if (receivers != null && edge instanceof ReflectiveCallEdge && receivers.isOpener(callee)) {
            // ReflectiveActionModel opened the receivers of the edge
            return;
        }
        JClass container = site.getContainer().getDeclaringClass();
        boolean byCaller = edge instanceof ReflectiveCallEdge && !model.isJdkOpener(container);
        if (fieldCheck != null) {
            if (byCaller) {
                fieldCheck.openAllBy(container, site);
            } else {
                fieldCheck.openAll(site);
            }
        }
        if (methodCheck != null) {
            if (byCaller) {
                methodCheck.openAllBy(container, site);
            } else {
                methodCheck.openAll(site);
            }
        }
    }
}
