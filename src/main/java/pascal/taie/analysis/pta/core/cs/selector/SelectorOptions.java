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

import pascal.taie.config.ConfigException;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.Predicate;

/**
 * The options of the context selector named by {@code cs}, given by the
 * pointer analysis option {@code selector-options} as a list of
 * {@code name=value}.
 * <p>
 * An option without effect is an error, not a silent no-op: the analysis ends
 * with a {@link ConfigException} that names the option when the selector does
 * not read it ({@link #requireRead}), and when the selector asks for the
 * methods an option selects but never tests a method against them
 * ({@link #requireTested}).
 */
public final class SelectorOptions {

    /**
     * The name of the option of the pointer analysis.
     */
    public static final String OPTION = "selector-options";

    private final Map<String, String> values = Maps.newLinkedHashMap();

    private final Set<String> read = Sets.newSet();

    /**
     * The options whose methods the selector asked for and has not tested yet.
     */
    private final Set<String> untested = Sets.newLinkedSet();

    /**
     * @param options the options, each as {@code name=value}
     * @throws ConfigException if an option has no name or no value, or is
     *                         given twice
     */
    public SelectorOptions(List<String> options) {
        for (String option : options) {
            int split = option.indexOf('=');
            if (split <= 0 || split == option.length() - 1) {
                throw new ConfigException(OPTION
                        + " needs a list of name=value, not '" + option + "'");
            }
            String name = option.substring(0, split);
            if (values.put(name, option.substring(split + 1)) != null) {
                throw new ConfigException(OPTION + " has '" + name + "' twice");
            }
        }
    }

    /**
     * @return the value of the option, empty if it is not given
     */
    public Optional<String> get(String name) {
        read.add(name);
        return Optional.ofNullable(values.get(name));
    }

    /**
     * @return whether a method is declared by a class whose name starts with
     * one of the prefixes that the option names, separated by {@code |};
     * empty if the option is not given. A selector must test methods against
     * the predicate, see {@link #requireTested}.
     * @throws ConfigException if a prefix is empty
     */
    public Optional<Predicate<JMethod>> getMethodsOfClasses(String name) {
        return get(name).map(value -> {
            List<String> prefixes = List.of(value.split("\\|", -1));
            if (prefixes.contains("")) {
                throw new ConfigException("The selector option '" + name
                        + "' has an empty class name prefix: " + value);
            }
            untested.add(name);
            return method -> {
                untested.remove(name);
                String className = method.getDeclaringClass().getName();
                return prefixes.stream().anyMatch(className::startsWith);
            };
        });
    }

    /**
     * To be called when the selector has been made.
     *
     * @param selector describes the selector, for the message
     * @throws ConfigException if the selector did not read a given option
     */
    public void requireRead(String selector) {
        refuse(values.keySet().stream().filter(name -> !read.contains(name)).toList(),
                selector, "does not read");
    }

    /**
     * To be called when the analysis has finished.
     *
     * @param selector describes the selector, for the message
     * @throws ConfigException if the selector read an option that selects
     *                         methods, but tested no method against it
     */
    public void requireTested(String selector) {
        refuse(List.copyOf(untested), selector, "reads but never applies");
    }

    private static void refuse(List<String> names, String selector, String fault) {
        if (!names.isEmpty()) {
            throw new ConfigException("The context selector " + selector + " "
                    + fault + " " + String.join(", ", names) + " of " + OPTION);
        }
    }
}
