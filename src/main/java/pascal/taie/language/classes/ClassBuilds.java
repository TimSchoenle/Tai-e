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

package pascal.taie.language.classes;

import java.util.concurrent.atomic.AtomicInteger;

/**
 * The builds of classes ({@link JClass#build}), over all worlds. The
 * superclass and the superinterfaces of a class are set only by that method,
 * so what was read from them is unchanged as long as {@link #count} is. This
 * requires that the collection {@link JClassBuilder#getInterfaces} returns,
 * which a class keeps without a copy, is not changed after the build.
 * Deserialization makes classes without a build: they are new objects, of
 * which nothing was read before.
 * <p>
 * The class hierarchy takes over the supertypes of a class when it is added
 * (index 0 or more) and never removes them: after another build, they
 * are no longer those of the class. Such a build sets
 * {@link #rebuiltInHierarchy} until the world is reset. The flag is not
 * serialized with the world: after loading a world in which a class was
 * rebuilt, it is not set, although the hierarchy loaded still has the old
 * supertypes.
 * <p>
 * It is a class of its own, not a part of {@link JClass}, to keep that
 * class's serialized form.
 */
public final class ClassBuilds {

    private static final AtomicInteger COUNT = new AtomicInteger();

    private static volatile boolean rebuiltInHierarchy;

    private ClassBuilds() {
    }

    /**
     * Called before a build of {@code jclass} sets anything.
     */
    static void begin(JClass jclass) {
        noteRebuild(jclass);
    }

    /**
     * Called after a build of {@code jclass} set its supertypes: a reader
     * that takes the number first and then reads supertypes the build
     * replaces finds another number afterwards.
     */
    static void end(JClass jclass) {
        // it may have been added to the hierarchy during the build
        noteRebuild(jclass);
        COUNT.incrementAndGet();
    }

    private static void noteRebuild(JClass jclass) {
        if (jclass.getIndex() >= 0) {
            rebuiltInHierarchy = true;
        }
    }

    /**
     * @return the number of builds that ended, also in the fallback of a
     * failed one, and of those left by an {@link Error} or by a fallback
     * that throws. A build whose builder throws before the supertypes are
     * set (by its type, modifiers, annotations or flags) begins without an
     * end and is not counted: it changed no supertype, but it can have
     * changed what was set before, as the type or the modifiers.
     */
    public static int count() {
        return COUNT.get();
    }

    /**
     * @return whether a class was built while in the class hierarchy, so
     * that its supertypes may differ from those the hierarchy has.
     */
    public static boolean rebuiltInHierarchy() {
        return rebuiltInHierarchy;
    }

    /**
     * Forgets {@link #rebuiltInHierarchy}; called when the world, and with
     * it the class hierarchy, is given up.
     */
    public static void reset() {
        rebuiltInHierarchy = false;
    }
}
