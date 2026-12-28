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

package pascal.taie.analysis.pta.core.cs.selector;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.config.ConfigException;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;

/**
 * The methods of the classes that come from the application class path
 * ({@code -acp}).
 * <p>
 * {@link JClass#isApplication()} holds for every class outside the JRE, also
 * for those of the libraries on {@code -cp}. This predicate asks which entry
 * of the two class paths a class was loaded from ({@link JClass#getOrigin()}).
 * Without an application class path every class outside the JRE is one of the
 * application.
 * <p>
 * A class outside the JRE that has no recorded origin, or whose origin is an
 * entry of neither class path, cannot be told. It counts as one of the
 * application, and {@link #unknown()} and {@link #report()} name it.
 */
public final class ApplicationMethods implements Predicate<JMethod> {

    private static final Logger logger = LoggerFactory.getLogger(ApplicationMethods.class);

    /**
     * The most class names in the warning of {@link #report()}.
     */
    private static final int NAMED = 20;

    private final Set<Path> application;

    private final Set<Path> libraries;

    private final Map<JClass, Boolean> answers = Maps.newMap();

    private final Set<String> unknown = Sets.newOrderedSet();

    /**
     * @param appClassPath the entries of the application class path
     * @param classPath    the entries of the class path of the libraries
     */
    public ApplicationMethods(List<String> appClassPath, List<String> classPath) {
        application = entries(appClassPath);
        libraries = entries(classPath);
    }

    /**
     * @throws ConfigException if no application class path is given, so that
     *                         the libraries count as the application
     */
    public ApplicationMethods requiredBy(String option) {
        if (application.isEmpty()) {
            throw new ConfigException(option
                    + " needs the application class path (-acp)");
        }
        return this;
    }

    private static Set<Path> entries(List<String> classPath) {
        return classPath.stream()
                .map(entry -> Path.of(entry).toAbsolutePath().normalize())
                .collect(Collectors.toUnmodifiableSet());
    }

    @Override
    public boolean test(JMethod method) {
        JClass declaring = method.getDeclaringClass();
        Boolean answer = answers.get(declaring);
        if (answer == null) {
            answer = isOfApplication(declaring);
            answers.put(declaring, answer);
        }
        return answer;
    }

    private boolean isOfApplication(JClass declaring) {
        if (application.isEmpty() || !declaring.isApplication()) {
            return declaring.isApplication();
        }
        String origin = declaring.getOrigin();
        Path entry = origin == null ? null : Path.of(origin);
        if (entry != null && application.contains(entry)) {
            return true;
        }
        if (entry != null && libraries.contains(entry)) {
            return false;
        }
        unknown.add(declaring.getName());
        return true;
    }

    /**
     * @return the names of the classes asked for so far whose class path
     * entry is not known
     */
    public Set<String> unknown() {
        return Set.copyOf(unknown);
    }

    /**
     * Warns of the classes whose class path entry is not known: their number
     * and the first names.
     */
    public void report() {
        if (!unknown.isEmpty()) {
            logger.warn("{} classes come from no known class path entry and count as the"
                            + " application's: {}{}", unknown.size(),
                    unknown.stream().limit(NAMED).collect(Collectors.joining(", ")),
                    unknown.size() > NAMED ? ", ..." : "");
        }
    }
}
