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
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * Option {@code probe-opener-sites} (a diagnostic, never in normal runs):
 * the {@code setAccessible} and {@code trySetAccessible} call sites in
 * classes of the JDK that make Method, Constructor or Field objects
 * accessible, with the members each opened first and the members each was
 * not let open ({@link ModuleOpeners}, counted per handler call, so a member
 * may count more than once); the top sites are logged at the end.
 */
final class OpenerSites {

    private static final Logger logger = LoggerFactory.getLogger(OpenerSites.class);

    /** The option that turns the probe on. */
    static final String OPTION = "probe-opener-sites";

    private static final int TOP = 20;

    /** Per call site: members opened first there, members not let open. */
    private final Map<Invoke, long[]> counts = Maps.newMap();

    /**
     * Counts one member at {@code site}: {@code opened} whether the site
     * opened it first, {@code denied} whether the site was not let open it.
     */
    void count(Invoke site, boolean opened, boolean denied) {
        long[] c = counts.computeIfAbsent(site, s -> new long[2]);
        if (opened) {
            c[0]++;
        }
        if (denied) {
            c[1]++;
        }
    }

    /**
     * Logs the sites with the most members, opened plus not let open.
     */
    void log() {
        List<Map.Entry<Invoke, long[]>> sites = new ArrayList<>(counts.entrySet());
        sites.sort((a, b) -> Long.compare(b.getValue()[0] + b.getValue()[1],
                a.getValue()[0] + a.getValue()[1]));
        long opened = 0;
        long denied = 0;
        for (Map.Entry<Invoke, long[]> e : sites) {
            opened += e.getValue()[0];
            denied += e.getValue()[1];
        }
        logger.info("Opener sites: {} sites in the JDK, {} members opened first, {} denials",
                sites.size(), opened, denied);
        for (Map.Entry<Invoke, long[]> e : sites.subList(0, Math.min(TOP, sites.size()))) {
            logger.info("Opener site: opened {} denials {} {} {}", e.getValue()[0], e.getValue()[1],
                    e.getKey().getContainer(), e.getKey());
        }
    }
}
