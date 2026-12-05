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

package pascal.taie.frontend.java.closedworld;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import org.objectweb.asm.ClassReader;

import java.io.IOException;
import java.io.InputStream;
import java.util.List;
import java.util.Objects;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ForNameConstantsTest {

    /**
     * Its methods load classes by name in the ways the reader knows, and name
     * classes otherwise.
     */
    @SuppressWarnings("unused")
    static final class Sample {

        static Class<?> byForName() throws ClassNotFoundException {
            return Class.forName("p.Named");
        }

        static String noLoad() {
            return "p.Other";
        }

        static Class<?> byLoader(ClassLoader loader) throws ClassNotFoundException {
            String name = "p.Loaded";
            return loader.loadClass(name);
        }

        static void notNames() throws ClassNotFoundException {
            Class.forName("[Ljava.lang.String;");
            Class.forName("not a name");
        }
    }

    @Test
    void readsTheConstantNamesOfMethodsThatLoadByName() throws IOException {
        String file = "/" + Sample.class.getName().replace('.', '/') + ".class";
        try (InputStream in = Objects.requireNonNull(ForNameConstantsTest.class.getResourceAsStream(file))) {
            assertEquals(List.of("p.Named", "p.Loaded"), ForNameConstants.read(new ClassReader(in)));
        }
    }

    @ParameterizedTest
    @ValueSource(strings = {"A", "p.Named", "a.b.C$D", "_x.$y"})
    void binaryNames(String text) {
        assertTrue(ForNameConstants.isBinaryName(text));
    }

    @ParameterizedTest
    @ValueSource(strings = {"", "[Ljava.lang.String;", "a/b/C", "not a name", "a..b", ".a", "a.", "1a.B"})
    void notBinaryNames(String text) {
        assertFalse(ForNameConstants.isBinaryName(text));
    }

    @ParameterizedTest
    @CsvSource(delimiter = '|', value = {
            "java/lang/Class|forName|(Ljava/lang/String;)Ljava/lang/Class;|true",
            "java/lang/Class|forName|(Ljava/lang/String;ZLjava/lang/ClassLoader;)Ljava/lang/Class;|true",
            "java/lang/Class|forName|(Ljava/lang/Module;Ljava/lang/String;)Ljava/lang/Class;|true",
            "x/Loader|loadClass|(Ljava/lang/String;)Ljava/lang/Class;|true",
            "x/Loader|loadClass|(Ljava/lang/String;Z)Ljava/lang/Class;|true",
            "x/Loader|loadClass|(Ljava/lang/String;)Ljava/lang/Object;|false",
            "x/Other|forName|(Ljava/lang/String;)Ljava/lang/Class;|false",
            "java/lang/Class|getName|()Ljava/lang/String;|false"})
    void loadsByName(String owner, String name, String descriptor, boolean expected) {
        assertEquals(expected, ForNameConstants.loadsByName(owner, name, descriptor));
    }
}
