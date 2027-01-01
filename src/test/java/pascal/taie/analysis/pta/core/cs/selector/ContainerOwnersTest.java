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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import javax.tools.ToolProvider;
import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code container-receiver-classes} on fixture
 * {@code containerowners}: the objects of the named classes and of their
 * subclasses keep their contents apart, every other container keeps the
 * selector's contexts, and a call that the selector analyses under its call
 * site stays there.
 */
class ContainerOwnersTest {

    private static final String DIR = "src/test/resources/pta/containerowners";

    @TempDir
    private static Path classes;

    /**
     * Compiles the library and the application to directories of their own:
     * a class file tells which class path entry it comes from.
     */
    @BeforeAll
    static void compile() {
        String library = classes.resolve("library").toString();
        compile(library, library, DIR + "-lib");
        compile(classes.resolve("app").toString(), library, DIR);
    }

    private static void compile(String out, String classPath, String sources) {
        String[] args = Stream.concat(Stream.of("-nowarn", "-d", out, "-cp", classPath),
                        Stream.of(new File(sources).list()).map(name -> sources + "/" + name))
                .toArray(String[]::new);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, args));
    }

    private static final String OWNERS = "java.util.ArrayList,java.util.HashMap,java.util.HashSet";

    /**
     * The named classes that helpers of the fixture make.
     */
    private static final String MADE = "java.util.ArrayList,java.util.HashSet";

    /**
     * Newer compilers hand the outer object of each inner class to
     * {@code Objects.requireNonNull}. Without this option the iterators and
     * views of all containers meet in that method, and so do the contents.
     */
    static final String PASSED = "identity-call-passthrough:lambda;pfg-transfer-union:true;";

    private static final String SCOPED =
            "1-pascal.taie.analysis.pta.core.cs.selector.other.ScopedSelector";

    /**
     * The sinks that read from a container of a named class or a subclass.
     */
    private static final Set<String> APART = Set.of("sinkList", "sinkGrown", "sinkArray",
            "sinkSet", "sinkMap", "sinkKey", "sinkOwn");

    private record Facts(Map<String, Set<String>> sinks, Set<String> edges) {
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-pascal.taie.analysis.pta.core.cs.selector.other.ForEachSelector"})
    void withoutOwnersAllContainersOfAKindMerge(String cs) {
        Facts facts = solve(cs, "");
        APART.forEach(sink -> assertHolds(facts, sink, Set.of("One", "Two"), Set.of("One", "Two")));
        assertHolds(facts, "sinkLinked", Set.of("One", "Two"), Set.of("One", "Two"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-pascal.taie.analysis.pta.core.cs.selector.other.ForEachSelector"})
    void theNamedContainersKeepTheirContentsApart(String cs) {
        Facts facts = solve(cs, OWNERS);
        APART.forEach(sink -> assertHolds(facts, sink, Set.of("One"), Set.of("Two")));
        assertHolds(facts, "sinkLinked", Set.of("One", "Two"), Set.of("One", "Two"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-pascal.taie.analysis.pta.core.cs.selector.other.ForEachSelector"})
    void theOwnersOnlyRemoveFacts(String cs) {
        Facts without = solve(cs, "");
        Facts with = solve(cs, OWNERS);
        Set<String> gained = Sets.newOrderedSet();
        gained.addAll(with.edges());
        gained.removeAll(without.edges());
        assertEquals(Set.of(), gained, "gained edges");
    }

    /**
     * One list gets two functions at two call sites. The selector runs each
     * under its call site; the owner alone would merge them.
     */
    @Test
    void aCallSiteContextOfTheSelectorStays() {
        solve("1-pascal.taie.analysis.pta.core.cs.selector.other.ForEachSelector", OWNERS);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JMethod forEach = Objects.requireNonNull(World.get().getClassHierarchy().getMethod(
                "<java.util.ArrayList: void forEach(java.util.function.Consumer)>"));
        List<Set<String>> functions = pta.getCSVars().stream()
                .filter(v -> v.getVar() == forEach.getIR().getParam(0))
                .map(v -> typesOf(v, "First", "Second"))
                .filter(types -> !types.isEmpty())
                .toList();
        assertEquals(2, functions.size(), functions.toString());
        functions.forEach(types -> assertEquals(1, types.size(), functions.toString()));
    }

    /**
     * Containers from one allocation site in a helper have one inside, also
     * under the option: their contents are apart only with
     * {@code maker-result-types} beside it.
     */
    @Test
    void theContainersOfAMakerNeedItsCalls() {
        Set<String> both = Set.of("One", "Two");
        Facts owners = solve("ci", OWNERS);
        Facts makers = solve("ci", OWNERS, ";maker-result-types:[" + OWNERS + "]");
        for (String sink : List.of("sinkMade", "sinkCopied", "sinkMadeSet", "sinkPassed",
                "sinkLibrary")) {
            assertHolds(owners, sink, both, both);
            assertHolds(makers, sink, Set.of("One"), Set.of("Two"));
        }
        APART.forEach(sink -> assertHolds(makers, sink, Set.of("One"), Set.of("Two")));
        assertHolds(makers, "sinkLinked", both, both);
        // the lists a library makes for itself
        assertHolds(makers, "sinkInside", both, both);
        // the lists a library makes and hands out, and what is copied out of them
        assertHolds(makers, "sinkHanded", both, both);
        assertHolds(makers, "sinkTaken", both, Set.of("Two"));
        Set<String> gained = Sets.newOrderedSet();
        gained.addAll(makers.edges());
        gained.removeAll(owners.edges());
        assertEquals(Set.of(), gained, "gained edges");
    }

    /**
     * A maker called by a constructor runs under the new object: each object
     * has a container of its own, and what is put into it stays there.
     */
    @Test
    void aMakerCalledUnderAReceiverMakesOnePerReceiver() {
        Facts facts = solve(SCOPED, OWNERS, ";maker-result-types:[" + MADE + "]");
        assertHolds(facts, "sinkHolder", Set.of("One"), Set.of("Two"));
    }

    /**
     * No context of more than two elements, and a creation context stands
     * alone: it holds a context itself, so one inside another context could
     * come into the next creation, and so on without end.
     */
    @Test
    void aCreationContextComesIntoNoOtherContext() {
        Facts facts = solve(SCOPED, OWNERS, ";maker-result-types:[" + MADE + "]"
                + ";lambda-creation-contexts:all-static;lambda-creation-nesting:1"
                + ";lambda-creation-nesting-direct:true;lambda-creation-root-context:true");
        // no call is lost: the function of a maker still gets the element
        assertTrue(facts.sinks().get("sinkHandled").contains("One"));
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Set<Context> contexts = Sets.newSet();
        pta.getCSCallGraph().reachableMethods().forEach(method -> contexts.add(method.getContext()));
        assertTrue(contexts.stream().anyMatch(LambdaCreation::isContext), "no creation context");
        pta.getCSObjects().forEach(obj -> contexts.add(obj.getContext()));
        for (Context context : contexts) {
            assertTrue(context.getLength() <= 2, context.toString());
            for (int i = 0; i < context.getLength(); i++) {
                assertTrue(context.getLength() == 1
                        || !(context.getElementAt(i) instanceof LambdaCreation), context.toString());
            }
        }
        // a lambda object stands under its creation, no list may
        pta.getCSObjects().stream()
                .filter(obj -> obj.getObject().getType().getName().equals("java.util.ArrayList"))
                .forEach(obj -> assertFalse(
                        LambdaCreation.isContext(obj.getContext()), obj.toString()));
    }

    /**
     * Of the containers of one maker, those that the list names share one
     * content, the others and those of another method stay apart.
     */
    @Test
    void theListedContainersShareTheirContents(@TempDir Path dir) throws IOException {
        String makers = ";maker-result-types:[" + MADE + "]";
        Set<String> one = Set.of("One");
        Set<String> two = Set.of("Two");
        Set<String> both = Set.of("One", "Two");
        Facts none = solve("ci", OWNERS);
        Facts apart = solve("ci", OWNERS, makers);
        for (String sink : List.of("sinkListed", "sinkListedOwn", "sinkListedMade",
                "sinkBeside", "sinkMadeBeside", "sinkElsewhere")) {
            assertHolds(apart, sink, one, two);
        }
        JMethod listed = Objects.requireNonNull(World.get().getClassHierarchy().getMethod(
                "<ContainerOwners: void listed()>"));
        List<Integer> calls = listed.getIR().stmts()
                .filter(stmt -> stmt instanceof Invoke call
                        && !call.isDynamic() && call.getMethodRef().getName().equals("newList"))
                .map(Stmt::getIndex).toList();
        List<Integer> own = listed.getIR().stmts()
                .filter(stmt -> stmt instanceof New made
                        && made.getRValue().getType().getName().equals("java.util.ArrayList"))
                .map(Stmt::getIndex).toList();
        List<Integer> made = listed.getIR().stmts()
                .filter(stmt -> stmt instanceof Invoke call && call.isDynamic())
                .map(Stmt::getIndex).toList();
        List<String> lines = Stream.of(calls.get(0), calls.get(1), own.get(0), own.get(1),
                        made.get(0), made.get(1))
                .map(index -> "ContainerOwners#listed()V\t" + index + "\tjava/util/ArrayList")
                .toList();
        String gone = "ContainerOwners#gone()V\t3\tjava/util/ArrayList";
        Path list = dir.resolve("shared.txt");
        Files.write(list, Stream.concat(Stream.of("# of a run", gone), lines.stream()).toList());
        Facts shared = solve("ci", OWNERS, makers + ";container-receiver-shared:" + list);
        assertHolds(shared, "sinkListed", both, both);
        assertHolds(shared, "sinkListedOwn", both, both);
        assertHolds(shared, "sinkListedMade", both, both);
        assertHolds(shared, "sinkBeside", one, two);
        assertHolds(shared, "sinkMadeBeside", one, two);
        assertHolds(shared, "sinkElsewhere", one, two);
        APART.forEach(sink -> assertHolds(shared, sink, one, two));
        // no less than apart, no more than with one content for all of a maker
        assertTrue(shared.edges().containsAll(apart.edges()), "lost edges");
        String options = "container-receiver-contexts:true;container-receiver-classes:[" + OWNERS
                + "]" + makers + ";container-receiver-shared:" + list + ";";
        for (String wrong : List.of(gone, "ContainerOwners listed 3", "# only a comment",
                lines.get(0).replace("listed()V", "listed()V ContainerOwners#listed()V"))) {
            Files.writeString(list, wrong);
            assertRefused("container-receiver-shared", options);
        }
        assertRefused("container-receiver-shared", options.replace("shared.txt", "missing.txt"));
        assertRefused("container-receiver-shared", "container-receiver-shared:" + list + ";");
    }

    /**
     * A list that a library makes for itself, and calls of static container
     * methods of the JDK and of another library, have an inside of their own
     * when they are listed: with the helpers, arrays, builders and iterators
     * behind the call.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-pascal.taie.analysis.pta.core.cs.selector.other.ForEachSelector"})
    void theListedPlacesHaveAnInsideOfTheirOwn(String cs, @TempDir Path dir) throws IOException {
        Set<String> one = Set.of("One");
        Set<String> two = Set.of("Two");
        Set<String> both = Set.of("One", "Two");
        List<String> kinds = List.of("sinkShelf", "sinkBuilt", "sinkCopyOf", "sinkSingle");
        List<String> beside = List.of("sinkShelfBeside", "sinkSingleBeside");
        Facts without = solve(cs, OWNERS);
        for (String sink : List.of("sinkInside", "sinkShelf", "sinkBuilt", "sinkCopyOf",
                "sinkSingle", "sinkShelfBeside", "sinkSingleBeside")) {
            assertHolds(without, sink, both, both);
        }
        String inside = made("<Library: java.lang.Object first(java.lang.Object)>",
                "Library#first(Ljava/lang/Object;)Ljava/lang/Object;");
        List<String> lines = Stream.concat(Stream.of("# of a run", inside), Stream.of(
                called("of", "store/Shelf", 0), called("of", "store/Shelf", 1),
                called("builder", "store/Shelf", 0), called("builder", "store/Shelf", 1),
                called("copyOf", "store/Shelf", 0), called("copyOf", "store/Shelf", 1),
                called("singletonList", "java/util/Collections", 0),
                called("singletonList", "java/util/Collections", 1))).toList();
        Path list = dir.resolve("owners.txt");
        Files.write(list, lines);
        Facts with = solve(cs, OWNERS, ";container-receiver-owners:" + list);
        assertHolds(with, "sinkInside", one, both);
        kinds.forEach(sink -> assertHolds(with, sink, one, two));
        beside.forEach(sink -> assertHolds(with, sink, both, both));
        APART.forEach(sink -> assertHolds(with, sink, one, two));
        assertHolds(with, "sinkLinked", both, both);
        Set<String> gained = Sets.newOrderedSet();
        gained.addAll(with.edges());
        gained.removeAll(without.edges());
        assertEquals(Set.of(), gained, "gained edges");
    }

    /**
     * {@code Optional} is no collection: it is a container class as soon as a
     * line names it. The calls that make one, the calls of {@code map} and the
     * empty one that all share each have an inside of their own then.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-pascal.taie.analysis.pta.core.cs.selector.other.ForEachSelector"})
    void theListedOptionalsKeepTheirValuesApart(String cs, @TempDir Path dir) throws IOException {
        Set<String> one = Set.of("One");
        Set<String> two = Set.of("Two");
        Set<String> both = Set.of("One", "Two");
        List<String> kinds = List.of("sinkWrapped", "sinkMaybe", "sinkMapped");
        Facts without = solve(cs, OWNERS);
        kinds.forEach(sink -> assertHolds(without, sink, both, both));
        List<String> lines = Stream.concat(Stream.of(emptyOptional()),
                method("<ContainerOwners: void optionals(boolean)>").getIR().stmts()
                        .filter(stmt -> stmt instanceof Invoke call && !call.isDynamic()
                                && Set.of("of", "ofNullable", "map").contains(call.getMethodRef().getName()))
                        .map(stmt -> "ContainerOwners#optionals(Z)V\t" + stmt.getIndex()
                                + "\tjava/util/Optional")).toList();
        assertEquals(8, lines.size(), lines.toString());
        Path list = dir.resolve("owners.txt");
        Files.write(list, lines);
        Facts with = solve(cs, OWNERS, ";container-receiver-owners:" + list);
        kinds.forEach(sink -> assertHolds(with, sink, one, two));
        assertHolds(with, "sinkWrappedBeside", both, both);
        APART.forEach(sink -> assertHolds(with, sink, one, two));
        Set<String> gained = Sets.newOrderedSet();
        gained.addAll(with.edges());
        gained.removeAll(without.edges());
        assertEquals(Set.of(), gained, "gained edges");
    }

    /**
     * {@code List.copyOf} and {@code List.of} with many elements make their
     * lists in {@code ImmutableCollections}, which is no container: a line on
     * the call separates them only with {@code container-receiver-immutable}.
     * Sets and maps are made in {@code Set} and {@code Map} themselves. The
     * empty ones that all calls share need lines of their own: their
     * constructors would run with those of the calls that no line names.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci", "1-pascal.taie.analysis.pta.core.cs.selector.other.ForEachSelector"})
    void theListedImmutableListsKeepTheirElementsApart(String cs, @TempDir Path dir) throws IOException {
        Set<String> one = Set.of("One");
        Set<String> two = Set.of("Two");
        Set<String> both = Set.of("One", "Two");
        List<String> madeThere = List.of("sinkListCopy", "sinkThree", "sinkOfArray");
        solve(cs, OWNERS);
        Stream<String> empty = method("<java.util.ImmutableCollections: void <clinit>()>").getIR().stmts()
                .filter(stmt -> stmt instanceof New made && made.getRValue().getType().getName()
                        .matches(".*\\$(List|Set|Map)N"))
                .map(stmt -> "java/util/ImmutableCollections#<clinit>()V\t" + stmt.getIndex() + "\t"
                        + ((New) stmt).getRValue().getType().getName().replace('.', '/'));
        List<String> lines = Stream.concat(empty, method("<ContainerOwners: void immutables()>").getIR().stmts()
                .filter(stmt -> stmt instanceof Invoke call && !call.isDynamic()
                        && Set.of("of", "copyOf").contains(call.getMethodRef().getName()))
                .map(stmt -> "ContainerOwners#immutables()V\t" + stmt.getIndex() + "\t"
                        + ((Invoke) stmt).getMethodRef().getDeclaringClass().getName().replace('.', '/')))
                .toList();
        assertEquals(12, lines.stream().filter(line -> line.startsWith("ContainerOwners#")).count(),
                lines.toString());
        Path list = dir.resolve("owners.txt");
        Files.write(list, lines);
        String listed = ";container-receiver-owners:" + list;
        Facts without = solve(cs, OWNERS, listed);
        Set<Context> before = immutableContexts();
        madeThere.forEach(sink -> assertHolds(without, sink, both, both));
        Facts with = solve(cs, OWNERS, listed + ";container-receiver-immutable:true");
        madeThere.forEach(sink -> assertHolds(with, sink, one, two));
        // only the listed calls split the static methods, no other caller does
        Set<String> owners = Sets.newSet();
        for (Context context : immutableContexts()) {
            if (context.getLength() == 1 && context.getElementAt(0) instanceof Invoke call
                    && call.getContainer().getName().equals("immutables")) {
                owners.add(call.toString());
            } else {
                assertTrue(before.stream().map(Context::toString).toList()
                        .contains(context.toString()), context.toString());
            }
        }
        assertEquals(8, owners.size(), owners.toString());
        for (Facts facts : List.of(without, with)) {
            assertHolds(facts, "sinkSetCopy", one, two);
            assertHolds(facts, "sinkMapCopy", one, two);
            assertHolds(facts, "sinkListCopyBeside", both, both);
            // a copy can be the empty list, whose one array from toArray becomes
            // the inside of each ArrayList made of it: a copy of a copy is wide
            assertHolds(facts, "sinkCopyOfCopy", both, both);
            APART.forEach(sink -> assertHolds(facts, sink, one, two));
        }
        Set<String> gained = Sets.newOrderedSet();
        gained.addAll(with.edges());
        gained.removeAll(without.edges());
        assertEquals(Set.of(), gained, "gained edges");
        assertRefused("container-receiver-immutable", "container-receiver-immutable:true;");
    }

    /**
     * @return the contexts of the static methods that make immutable lists
     */
    private static Set<Context> immutableContexts() {
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        return pta.getCSCallGraph().reachableMethods()
                .filter(method -> method.getMethod().isStatic() && method.getMethod()
                        .getDeclaringClass().getName().equals("java.util.ImmutableCollections")
                        && method.getMethod().getName().startsWith("list"))
                .map(method -> method.getContext())
                .collect(Collectors.toSet());
    }

    private static String emptyOptional() {
        return newIn("<java.util.Optional: void <clinit>()>", "java.util.Optional",
                "java/util/Optional#<clinit>()V");
    }

    /**
     * The start of some plugins and guards reads class files, and a class
     * whose IR is built has none left: a list must take none away.
     */
    @Test
    void theListTakesNoClassFileFromTheStart(@TempDir Path dir) throws IOException {
        solve("ci", OWNERS);
        Path list = dir.resolve("owners.txt");
        Files.write(list, List.of(called("of", "store/Shelf", 0), emptyOptional(),
                made("<Library: java.lang.Object first(java.lang.Object)>",
                        "Library#first(Ljava/lang/Object;)Ljava/lang/Object;")));
        String plugin = ";plugins:[" + ClassFiles.class.getName() + "]";
        solve("ci", OWNERS, plugin);
        Set<String> without = ClassFiles.released;
        assertFalse(without.contains("start Library"), without.toString());
        solve("ci", OWNERS, plugin + ";container-receiver-owners:" + list);
        assertEquals(without, ClassFiles.released);
    }

    /**
     * Notes the classes that have no class file any more when the plugins get
     * the solver and when they start.
     */
    public static final class ClassFiles implements Plugin {

        private static Set<String> released = Set.of();

        private Solver solver;

        @Override
        public void setSolver(Solver solver) {
            this.solver = solver;
            released = Sets.newOrderedSet();
            note("solver ");
        }

        @Override
        public void onStart() {
            note("start ");
        }

        private void note(String when) {
            solver.getHierarchy().allClasses()
                    .filter(c -> !c.isPhantom() && c.getClassSource() == null)
                    .forEach(c -> released.add(when + c));
        }
    }

    /**
     * Each line must name a container of a library.
     */
    @Test
    void aLineThatNamesNoLibraryContainerIsRefused(@TempDir Path dir) throws IOException {
        solve("ci", OWNERS);
        String shelf = called("of", "store/Shelf", 0);
        String single = called("singletonList", "java/util/Collections", 0);
        String unused = made("<Library: java.util.List unused()>",
                "Library#unused()Ljava/util/List;");
        String own = newIn("<ContainerOwners: void subclasses()>", "OwnMap",
                "ContainerOwners#subclasses()V");
        String noContainer = newIn("<Library: void <init>()>", "java.lang.Object",
                "Library#<init>()V");
        Path list = dir.resolve("owners.txt");
        String options = "container-receiver-contexts:true;container-receiver-classes:[" + OWNERS
                + "];container-receiver-owners:" + list + ";";
        for (String gone : List.of(
                shelf.replaceAll("\t\\d+\t", "\t0\t"), // another statement
                shelf.replaceAll("\t\\d+\t", "\t9999\t"), // no statement
                shelf.replace("factories()", "gone()"), // no method
                shelf.replace("ContainerOwners#", "Gone#"), // no class
                shelf.replace("store/Shelf", "java/util/ArrayList"), // not the class that declares the method
                unused.replace("ArrayList", "LinkedList"), // makes another class
                own, noContainer,
                called("get", "java/util/List", 0), // an instance call of a collection
                called("get", "java/util/Optional", 0))) { // not the class that declares the method
            Files.write(list, List.of(single, gone));
            assertRefused("container-receiver-owners", options);
        }
        Files.writeString(list, unused);
        assertRefused("container-receiver-owners changed nothing", options);
        Files.writeString(list, single);
        assertRefused("container-receiver-owners", "container-receiver-owners:" + list + ";");
    }

    /**
     * @return the line for a call in {@code ContainerOwners.factories}
     */
    private static String called(String name, String declaring, int number) {
        List<Integer> calls = method("<ContainerOwners: void factories()>").getIR().stmts()
                .filter(stmt -> stmt instanceof Invoke call && !call.isDynamic()
                        && call.getMethodRef().getName().equals(name))
                .map(Stmt::getIndex).toList();
        return "ContainerOwners#factories()V\t" + calls.get(number) + "\t" + declaring;
    }

    private static String made(String signature, String text) {
        return newIn(signature, "java.util.ArrayList", text);
    }

    /**
     * @return the line for the first allocation of the class in the method
     */
    private static String newIn(String signature, String className, String text) {
        int index = method(signature).getIR().stmts()
                .filter(stmt -> stmt instanceof New made
                        && made.getRValue().getType().getName().equals(className))
                .findFirst().orElseThrow().getIndex();
        return text + "\t" + index + "\t" + className.replace('.', '/');
    }

    private static JMethod method(String signature) {
        return Objects.requireNonNull(
                World.get().getClassHierarchy().getMethod(signature), signature);
    }

    @Test
    void aNameThatChangesNothingIsRefused() {
        for (String name : List.of("java.util.NoSuchList", "java.lang.String", "One")) {
            assertRefused(name, "container-receiver-contexts:true;"
                    + "container-receiver-classes:[" + name + "];");
        }
        assertRefused("container-receiver-contexts",
                "container-receiver-classes:[java.util.ArrayList];");
    }

    private static void assertRefused(String text, String options) {
        Throwable thrown = assertThrows(ConfigException.class, () -> run("ci", options));
        assertTrue(thrown.getMessage().contains(text), thrown.getMessage());
    }

    private static void assertHolds(Facts facts, String sink, Set<String> first, Set<String> second) {
        assertEquals(first, facts.sinks().get(sink + "1"), sink + "1");
        assertEquals(second, facts.sinks().get(sink + "2"), sink + "2");
    }

    private static void run(String cs, String options) {
        Main.main("-cp", classes.resolve("library").toString(),
                "-acp", classes.resolve("app").toString(), "-m", "ContainerOwners",
                "-a", "pta=cs:" + cs + ";implicit-entries:false;only-app:false;" + PASSED + options);
    }

    /**
     * @param owners the names of the owner classes, empty: the option is off
     */
    private static Facts solve(String cs, String owners) {
        return solve(cs, owners, "");
    }

    private static Facts solve(String cs, String owners, String more) {
        run(cs, owners.isEmpty() ? "" : "container-receiver-contexts:true;"
                + "container-receiver-classes:[" + owners + "]" + more + ";");
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> sinks = Maps.newOrderedMap();
        for (CSVar v : pta.getCSVars()) {
            JMethod method = v.getVar().getMethod();
            if (method.getName().startsWith("sink") && v.getVar() == method.getIR().getParam(0)) {
                sinks.computeIfAbsent(method.getName(), k -> Sets.newOrderedSet()).addAll(typesOf(v, "One", "Two"));
            }
        }
        return new Facts(sinks, pta.getCallGraph().edges()
                .map(e -> e.getKind() + " " + e.getCallSite() + " -> " + e.getCallee())
                .collect(Collectors.toCollection(Sets::newOrderedSet)));
    }

    /**
     * @return which of the classes have objects that the variable holds
     */
    private static Set<String> typesOf(CSVar v, String... classes) {
        Set<String> types = Sets.newOrderedSet();
        PointsToSet pts = v.getPointsToSet();
        if (pts != null) {
            pts.objects().forEach(o -> {
                String type = o.getObject().getType().getName();
                if (List.of(classes).contains(type)) {
                    types.add(type);
                }
            });
        }
        return types;
    }
}
