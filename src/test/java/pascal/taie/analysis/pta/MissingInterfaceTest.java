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

package pascal.taie.analysis.pta;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.lang.reflect.Field;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * A missing interface is null among the interfaces of a class (a class loader
 * may give no phantom class for it): the pointer analysis passes it over.
 */
class MissingInterfaceTest {

    private static final String SOURCE = """
            public class MissingInterface {
                interface Top {
                    Object INITIALIZED = new Object();

                    default void unused() {
                    }
                }

                interface Function extends Top {
                    Receiver apply(Receiver receiver);
                }

                static class Receiver implements Top {
                    Receiver called() {
                        return new LaterReceiver();
                    }
                }

                // reaches the call after the method reference did
                static class LaterReceiver extends Receiver {
                    @Override
                    Receiver called() {
                        return this;
                    }
                }

                public static void main(String[] args) {
                    Function function = Receiver::called;
                    Receiver receiver = new Receiver();
                    while (true) {
                        receiver = function.apply(receiver);
                    }
                }
            }
            """;

    private static final List<String> NAMES = List.of(
            "MissingInterface$Top", "MissingInterface$Function", "MissingInterface$Receiver");

    @TempDir
    Path classes;

    /**
     * Puts a missing interface before the interfaces of the classes {@link #NAMES}.
     */
    public static class AddsMissingInterfaces implements Plugin {

        @Override
        public void setSolver(Solver solver) {
            for (String name : NAMES) {
                JClass jclass = solver.getHierarchy().getClass(name);
                assertNotNull(jclass, name);
                List<JClass> interfaces = new ArrayList<>();
                interfaces.add(null);
                interfaces.addAll(jclass.getInterfaces());
                try {
                    Field field = JClass.class.getDeclaredField("interfaces");
                    field.setAccessible(true);
                    field.set(jclass, interfaces);
                } catch (ReflectiveOperationException e) {
                    throw new AssertionError(e);
                }
            }
        }
    }

    @Test
    void missingInterfaceIsPassedOver() throws Exception {
        Path source = Files.writeString(classes.resolve("MissingInterface.java"), SOURCE);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(
                null, null, null, "--release", "17", "-d", classes.toString(), source.toString()));
        Files.delete(source);
        Main.main("-cp", classes.toString(), "-m", "MissingInterface",
                "-a", "pta=implicit-entries:false;handle-invokedynamic:true;cs:ci;"
                        + "initialize-default-superinterfaces:true;"
                        + "plugins:[" + AddsMissingInterfaces.class.getName() + "];");
        PointerAnalysisResult result = World.get().getResult(PointerAnalysis.ID);
        Set<String> reached = result.getCallGraph().reachableMethods()
                .map(JMethod::toString).collect(Collectors.toSet());
        for (String name : List.of("Receiver", "LaterReceiver")) {
            assertTrue(reached.contains("<MissingInterface$" + name
                    + ": MissingInterface$Receiver called()>"), name);
        }
        assertTrue(reached.contains("<MissingInterface$Top: void <clinit>()>"));
    }
}
