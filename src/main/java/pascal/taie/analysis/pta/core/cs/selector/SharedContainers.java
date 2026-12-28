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

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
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
import java.util.Set;
import java.util.stream.Collectors;

/**
 * The containers that share their contents although they are of a named class
 * (pta option {@code container-receiver-shared}). A container that holds
 * nearly everything the program puts into any container gains nothing from an
 * inside of its own, and costs one copy of every call edge into the container
 * classes. Which ones these are is known only after a solve, so an earlier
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
 * places; a list of which no line matches is refused.
 */
public final class SharedContainers {

    private static final Logger logger = LoggerFactory.getLogger(SharedContainers.class);

    public static final String OPTION = "container-receiver-shared";

    /**
     * The most lines that matched nothing the log names.
     */
    private static final int MAX_NAMED = 20;

    private final Path file;

    private final String digest;

    private final Set<String> places;

    private final Set<String> used = Sets.newSet();

    private SharedContainers(Path file, String digest, Set<String> places) {
        this.file = file;
        this.digest = digest;
        this.places = places;
    }

    /**
     * @throws ConfigException if the file cannot be read, a line is none of
     *                         the described form, or there is none
     */
    public static SharedContainers read(String name) {
        Path file;
        byte[] bytes;
        try {
            file = Path.of(name);
            bytes = Files.readAllBytes(file);
        } catch (IOException | InvalidPathException e) {
            throw new ConfigException(OPTION + ": cannot read " + name, e);
        }
        Set<String> places = Sets.newOrderedSet();
        new String(bytes, StandardCharsets.UTF_8).lines()
                .filter(line -> !line.startsWith("#") && !line.isBlank())
                .forEach(line -> {
                    if (!line.matches("[^\\s#]+#[^\\s]+\\([^\\s]*\\)[^\\s]+\t\\d+\t[^\\s]+")) {
                        throw new ConfigException(OPTION + ": no place in line '" + line + "'");
                    }
                    places.add(line);
                });
        if (places.isEmpty()) {
            throw new ConfigException(OPTION + ": no place in " + name);
        }
        return new SharedContainers(file, digest(bytes), places);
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
        String place = placeOf(heapContext, obj);
        if (place == null || !places.contains(place)) {
            return false;
        }
        used.add(place);
        return true;
    }

    /**
     * @return the line that names the container, {@code null} if its heap
     * context is no call site or it has no allocation
     */
    static @Nullable String placeOf(Context heapContext, Obj obj) {
        JMethod method;
        int index;
        int length = heapContext.getLength();
        if (length > 0) {
            if (!(heapContext.getElementAt(length - 1) instanceof Invoke site)) {
                return null;
            }
            method = site.getContainer();
            index = site.getIndex();
        } else if (obj.getAllocation() instanceof Stmt allocation
                && obj.getContainerMethod().isPresent()) {
            method = obj.getContainerMethod().get();
            index = allocation.getIndex();
        } else {
            return null;
        }
        return internalName(method.getDeclaringClass().getName()) + "#" + method.getName()
                + "(" + method.getParamTypes().stream()
                .map(BytecodeDescriptors::toBytecodeDescriptor).collect(Collectors.joining())
                + ")" + BytecodeDescriptors.toBytecodeDescriptor(method.getReturnType())
                + "\t" + index + "\t" + internalName(obj.getType().getName());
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
        logger.info("{}: {} lines, used {}, unused {}, sha-256 {}, {}", OPTION, places.size(),
                used.size(), places.size() - used.size(), digest, file);
        places.stream().filter(place -> !used.contains(place)).limit(MAX_NAMED)
                .forEach(place -> logger.info("{}: unused {}", OPTION, place));
        if (used.isEmpty()) {
            throw new ConfigException(OPTION + " changed nothing: no container has a place of "
                    + file);
        }
    }
}
