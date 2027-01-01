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
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.MethodHandle;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.MethodNames;
import pascal.taie.language.type.BytecodeDescriptors;
import pascal.taie.util.collection.Sets;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.HexFormat;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

/**
 * Containers named by the places that make them, read from a file. Two options
 * of the pointer analysis take such a list:
 * <ul>
 * <li>{@code container-receiver-shared}: the containers that share their
 * contents although they are of a named class. A container that holds
 * nearly everything the program puts into any container gains nothing from an
 * inside of its own, and costs one copy of every call edge into the container
 * classes;</li>
 * <li>{@code container-receiver-owners}: the containers that have an inside of
 * their own although they are of no named class, or a library makes them for
 * itself. Such a line can also name a call of a static container method
 * ({@code Map.of}): the statement of the call and the class that declares the
 * method. All that this method makes shares one inside then. For a class that
 * is no collection ({@code java.util.Optional}) the statement can also be the
 * call of an instance method that returns the class ({@code map}).</li>
 * </ul>
 * Which ones these are is known only after a solve, so an earlier
 * solve of the same program writes the list.
 * <p>
 * A line names a container by its place, separated by tabs:
 * <pre>
 * package/Class#method(Ldescriptor;)V &lt;tab&gt; 12 &lt;tab&gt; java/util/ArrayList
 * </pre>
 * the method and the index of the statement in its IR, and the class of the
 * container. The statement is the call of the maker that gave the container
 * its heap context ({@link MakerSiteSelector}), else its allocation, for a
 * constructor reference the {@code invokedynamic} that makes it. Lines that
 * start with {@code #} say where the list comes from.
 * <p>
 * The list only chooses contexts: a wrong line makes contents wider, a
 * missing one costs time, and neither loses a fact. So a line that matches
 * nothing is only named in the log, as a new release of the program moves
 * places; a list of which no line matches is refused. {@link #requirePlaces}
 * is stricter: it refuses a line whose statement makes no such container.
 */
public final class ContainerPlaces {

    private static final Logger logger = LoggerFactory.getLogger(ContainerPlaces.class);

    /**
     * The option that names the containers without an inside of their own.
     */
    public static final String SHARED = "container-receiver-shared";

    /**
     * The option that names further containers with an inside of their own.
     */
    public static final String OWNERS = "container-receiver-owners";

    /**
     * The most lines that matched nothing the log or a message names.
     */
    private static final int MAX_NAMED = 20;

    private final String option;

    private final Path file;

    private final String digest;

    private final Set<String> places;

    private final Set<String> used = Sets.newSet();

    private ContainerPlaces(String option, Path file, String digest, Set<String> places) {
        this.option = option;
        this.file = file;
        this.digest = digest;
        this.places = places;
    }

    /**
     * @param option the option that names the file, for the messages
     * @throws ConfigException if the file cannot be read, a line is none of
     *                         the described form, or there is none
     */
    public static ContainerPlaces read(String option, String name) {
        Path file;
        byte[] bytes;
        try {
            file = Path.of(name);
            bytes = Files.readAllBytes(file);
        } catch (IOException | InvalidPathException e) {
            throw new ConfigException(option + ": cannot read " + name, e);
        }
        Set<String> places = Sets.newOrderedSet();
        new String(bytes, StandardCharsets.UTF_8).lines()
                .filter(line -> !line.startsWith("#") && !line.isBlank())
                .forEach(line -> {
                    if (!line.matches("[^\\s#]+#[^\\s]+\\([^\\s]*\\)[^\\s]+\t\\d+\t[^\\s]+")) {
                        throw new ConfigException(option + ": no place in line '" + line + "'");
                    }
                    places.add(line);
                });
        if (places.isEmpty()) {
            throw new ConfigException(option + ": no place in " + name);
        }
        return new ContainerPlaces(option, file, digest(bytes), places);
    }

    /**
     * @return the names of the listed classes
     */
    Set<String> classNames() {
        return places.stream()
                .map(place -> place.substring(place.lastIndexOf('\t') + 1).replace('/', '.'))
                .collect(Collectors.toCollection(Sets::newOrderedSet));
    }

    /**
     * Builds the IR of the methods that the lines name.
     *
     * @throws ConfigException if the statement of a line does not exist or
     *                         neither makes an object of the class of the
     *                         line nor calls a method of it that can be listed
     */
    void requirePlaces(ClassHierarchy hierarchy) {
        List<String> gone = places.stream()
                .filter(place -> !isPlace(place, hierarchy)).toList();
        if (!gone.isEmpty()) {
            throw new ConfigException(option + ": " + gone.size() + " of " + places.size()
                    + " lines of " + file + " name no container of the program, as "
                    + String.join("; ", gone.subList(0, Math.min(MAX_NAMED, gone.size()))));
        }
    }

    private static boolean isPlace(String place, ClassHierarchy hierarchy) {
        String[] cells = place.split("\t");
        JClass declaring = hierarchy.getClass(
                cells[0].substring(0, cells[0].indexOf('#')).replace('/', '.'));
        JClass made = hierarchy.getClass(cells[2].replace('/', '.'));
        if (declaring == null || made == null) {
            return false;
        }
        int index = Integer.parseInt(cells[1]);
        return declaring.getDeclaredMethods().stream()
                .filter(method -> !method.isAbstract() && !method.isNative())
                .filter(method -> textOf(method).equals(cells[0]))
                .map(method -> method.getIR().getStmts())
                .anyMatch(stmts -> index < stmts.size()
                        && makes(stmts.get(index), made));
    }

    /**
     * @return whether the statement allocates an object of the class, calls a
     * static method of the class (for a wrapper also one that returns the
     * class), or makes a reference to a constructor of it
     */
    private static boolean makes(Stmt stmt, JClass made) {
        if (stmt instanceof New allocation) {
            return allocation.getRValue().getType().equals(made.getType());
        }
        if (!(stmt instanceof Invoke call)) {
            return false;
        }
        if (call.getInvokeExp() instanceof InvokeDynamic function) {
            return function.getBootstrapArgs().stream().anyMatch(argument ->
                    argument instanceof MethodHandle handle && handle.isMethodRef()
                            && handle.getMethodRef().getName().equals(MethodNames.INIT)
                            && handle.getMethodRef().getDeclaringClass().equals(made));
        }
        return call.getMethodRef().getDeclaringClass().equals(made)
                && (call.isStatic() || ContainerReceiverSelector.WRAPPERS.contains(made.getName())
                && call.getMethodRef().getReturnType().equals(made.getType()));
    }

    private static String digest(byte[] bytes) {
        try {
            return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes));
        } catch (NoSuchAlgorithmException e) {
            throw new IllegalStateException("each JRE has SHA-256", e);
        }
    }

    /**
     * @return whether the list names the container; to be asked only for
     * objects that would be owners without the list
     */
    boolean contains(Context heapContext, Obj obj) {
        int length = heapContext.getLength();
        if (length == 0) {
            return containsAllocation(obj);
        }
        return heapContext.getElementAt(length - 1) instanceof Invoke site
                && contains(placeOf(site.getContainer(), site, obj.getType().getName()));
    }

    /**
     * @return whether the list names the allocation of the object
     */
    boolean containsAllocation(Obj obj) {
        return obj.getAllocation() instanceof Stmt allocation
                && obj.getContainerMethod().isPresent()
                && contains(placeOf(obj.getContainerMethod().get(), allocation,
                obj.getType().getName()));
    }

    /**
     * @param call a call of a static method, or one of a wrapper
     * @return whether the list names the call
     */
    boolean containsCall(Invoke call) {
        return contains(placeOf(call.getContainer(), call,
                call.getMethodRef().getDeclaringClass().getName()));
    }

    private boolean contains(String place) {
        if (!places.contains(place)) {
            return false;
        }
        used.add(place);
        return true;
    }

    private static String placeOf(JMethod method, Stmt stmt, String className) {
        return textOf(method) + "\t" + stmt.getIndex() + "\t" + internalName(className);
    }

    private static String textOf(JMethod method) {
        return internalName(method.getDeclaringClass().getName()) + "#" + method.getName()
                + "(" + method.getParamTypes().stream()
                .map(BytecodeDescriptors::toBytecodeDescriptor).collect(Collectors.joining())
                + ")" + BytecodeDescriptors.toBytecodeDescriptor(method.getReturnType());
    }

    private static String internalName(String name) {
        return name.replace('.', '/');
    }

    /**
     * To be called when the analysis has ended: says which lines matched.
     *
     * @throws ConfigException if no line matched: the option changed nothing
     */
    public void report() {
        logger.info("{}: {} lines, used {}, unused {}, sha-256 {}, {}", option, places.size(),
                used.size(), places.size() - used.size(), digest, file);
        places.stream().filter(place -> !used.contains(place)).limit(MAX_NAMED)
                .forEach(place -> logger.info("{}: unused {}", option, place));
        if (used.isEmpty()) {
            throw new ConfigException(option + " changed nothing: no container has a place of "
                    + file);
        }
    }
}
