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

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.frontend.java.closedworld.ResourceClassLists;
import pascal.taie.frontend.java.closedworld.ResourceClassLists.Format;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

/**
 * Option {@code resource-class-lists}: the classes that a library loads by
 * the names in a resource file ({@link ResourceClassLists}; no premise, adds
 * facts only). The call of {@code ClassLoader.loadClass(String)} in the
 * loading method of each {@link Format} gives the Class objects of the
 * classes named in the files of the class path. What the library then does
 * with them (static factories, builders, constructors, fields) is its own
 * code, which the reflection models follow.
 * <p>
 * The call keeps the unknown class that {@link ClassObjModel} gives it: a
 * file that only exists when the program runs can name further classes.
 * {@code loadClass} starts no class, so this model starts none.
 * <p>
 * A format stands down with one log line, giving no fact, when a file of it
 * cannot be read or the loading method is not of the expected shape. Nothing
 * is said of a format whose loading class is not in the world.
 */
final class ResourceClassListModel implements Plugin {

    private static final Logger logger = LoggerFactory.getLogger(ResourceClassListModel.class);

    /**
     * The key of the result that holds the named classes that are not in the
     * world, of each format whose loading method is reached.
     */
    static final String LEFT_OUT_KEY = "resource-class-lists-left-out";

    private static final String LOAD_CLASS =
            "<java.lang.ClassLoader: java.lang.Class loadClass(java.lang.String)>";

    private final Solver solver;

    private final MetaObjHelper helper;

    /**
     * The result of the loading call and the classes it gives.
     */
    private record Site(Format format, Var result, List<JClass> classes, Set<String> absent) {
    }

    private final Map<JMethod, Site> sites;

    private final Set<String> leftOut = new TreeSet<>();

    private ResourceClassListModel(Solver solver, MetaObjHelper helper, Map<JMethod, Site> sites) {
        this.solver = solver;
        this.helper = helper;
        this.sites = sites;
    }

    static ResourceClassListModel of(Solver solver, MetaObjHelper helper) {
        Map<JMethod, Site> sites = Maps.newMap();
        if (!World.get().hasResult(ResourceClassLists.RESULT_KEY)) {
            logger.warn("{} stands down: the world holds no class lists (the option was not in the"
                    + " -a pta options when the world was built)", ResourceClassLists.OPTION);
            return new ResourceClassListModel(solver, helper, sites);
        }
        ResourceClassLists lists = World.get().getResult(ResourceClassLists.RESULT_KEY);
        ClassHierarchy hierarchy = solver.getHierarchy();
        for (Format format : Format.values()) {
            JClass loader = hierarchy.getClass(format.loader());
            if (loader == null || loader.isPhantom()) {
                continue;
            }
            String reason = lists.standDownReason(format);
            JMethod method = hierarchy.getMethod(format.loadingMethod());
            Var result = method == null || method.isAbstract() || method.isNative() ? null
                    : ServiceLoaderModel.loadingResult(method.getIR(), LOAD_CLASS);
            if (reason == null && result == null) {
                reason = format.loadingMethod() + " is missing or has not exactly one call of "
                        + LOAD_CLASS + " with a result";
            }
            if (reason != null) {
                logger.warn("{} stands down for {}: {}", ResourceClassLists.OPTION, format, reason);
                continue;
            }
            List<JClass> classes = new ArrayList<>();
            Set<String> absent = Sets.newLinkedSet();
            for (String name : lists.namesOf(format)) {
                JClass named = hierarchy.getClass(name);
                if (named == null || named.isPhantom()) {
                    absent.add(name);
                } else {
                    classes.add(named);
                }
            }
            sites.put(method, new Site(format, result, classes, absent));
        }
        return new ResourceClassListModel(solver, helper, sites);
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        Site site = sites.get(csMethod.getMethod());
        if (site == null) {
            return;
        }
        for (JClass named : site.classes()) {
            solver.addVarPointsTo(csMethod.getContext(), site.result(), helper.getMetaObj(named));
        }
        leftOut.addAll(site.absent());
    }

    @Override
    public void onFinish() {
        solver.getResult().storeResult(LEFT_OUT_KEY, Set.copyOf(leftOut));
        sites.values().forEach(site -> logger.info("{}: {} has {} classes, {} named ones are not in the world",
                ResourceClassLists.OPTION, site.format(), site.classes().size(), site.absent().size()));
        if (!leftOut.isEmpty()) {
            logger.warn("{}: named classes that are not in the world get no object: {}",
                    ResourceClassLists.OPTION, leftOut);
        }
    }
}
