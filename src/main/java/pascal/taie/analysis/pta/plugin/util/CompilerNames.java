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

package pascal.taie.analysis.pta.plugin.util;

import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;

import java.util.List;

/**
 * Members whose names javac numbers: a check that looks one up takes the
 * family of the name and picks the member by its body, so another number in
 * another release of a library needs no code.
 */
public final class CompilerNames {

    private CompilerNames() {
    }

    /**
     * @return the non-bridge methods of {@code c} named
     * {@code lambda$<enclosing>$<digits>} (javac's names of the lambda
     * bodies of the method {@code enclosing}), in declaration order
     */
    public static List<JMethod> lambdaBodies(JClass c, String enclosing) {
        String prefix = "lambda$" + enclosing + "$";
        return c.getDeclaredMethods().stream()
                .filter(m -> !m.getModifiers().contains(Modifier.BRIDGE)
                        && isNumbered(m.getName(), prefix))
                .toList();
    }

    private static boolean isNumbered(String name, String prefix) {
        if (!name.startsWith(prefix) || name.length() == prefix.length()) {
            return false;
        }
        for (int i = prefix.length(); i < name.length(); ++i) {
            char ch = name.charAt(i);
            if (ch < '0' || ch > '9') {
                return false;
            }
        }
        return true;
    }
}
