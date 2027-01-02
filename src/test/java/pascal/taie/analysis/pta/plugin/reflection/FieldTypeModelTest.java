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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-field-types}: a program fills the fields of an
 * object with an array or an enum constant it makes by the declared type, as
 * libraries do that read a configuration.
 */
class FieldTypeModelTest {

    private static final String ON = "reflection-field-types:true;";

    private static final String SOURCE = """
            import java.lang.reflect.*;
            public class FieldTypes {
                interface Part { void work(); }
                static class Wheel implements Part { public void work() { } }
                enum Colour { RED { void paint() { } }; void paint() { } }
                enum Unused { NONE }
                static class Settings {
                    Part[] parts;
                    Colour colour;
                    int size;
                }

                static Object make(Class<?> type, Object content) {
                    if (type.isArray()) {
                        Object[] array = (Object[]) Array.newInstance(type.getComponentType(), 1);
                        array[0] = content;
                        return array;
                    }
                    return type.isEnum() ? type.getEnumConstants()[0] : null;
                }

                public static void main(String[] args) throws Exception {
                    Settings settings = new Settings();
                    for (Field field : Settings.class.getDeclaredFields()) {
                        field.set(settings, make(field.getType(), new Wheel()));
                    }
                    settings.parts[0].work();
                    settings.colour.paint();
                }
            }
            """;

    private static final String WORK = "<FieldTypes$Wheel: void work()>";

    private static final String PAINT = "<FieldTypes$Colour$1: void paint()>";

    @TempDir
    Path dir;

    @AfterEach
    void reset() {
        World.reset();
    }

    private PointerAnalysisResult solve(String options) throws IOException {
        Path source = dir.resolve("FieldTypes.java");
        Files.writeString(source, SOURCE);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-d", dir.toString(), "-nowarn", source.toString()));
        Main.main("-cp", dir.toString(), "-m", "FieldTypes", "-a",
                "pta=implicit-entries:false;only-app:false;"
                        + "reflection-inference:string-constant;" + options);
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static boolean reached(PointerAnalysisResult result, String method) {
        return result.getCallGraph().reachableMethods().anyMatch(m -> m.toString().equals(method));
    }

    @Test
    void offGivesNoType() throws IOException {
        PointerAnalysisResult result = solve("reflection-members:true;");
        assertFalse(reached(result, WORK));
        assertFalse(reached(result, PAINT));
    }

    @ParameterizedTest
    @ValueSource(strings = {"reflection-members:true;", "reflection-members:true;reflection-members-unify:true;"})
    void theTypeOfAFieldMakesItsValue(String members) throws IOException {
        PointerAnalysisResult result = solve(members + ON);
        assertTrue(reached(result, WORK));
        assertTrue(reached(result, PAINT));
        assertTrue(reached(result, "<FieldTypes$Colour: FieldTypes$Colour[] values()>"));
        assertFalse(reached(result, "<FieldTypes$Unused: FieldTypes$Unused[] values()>"));
    }
}
