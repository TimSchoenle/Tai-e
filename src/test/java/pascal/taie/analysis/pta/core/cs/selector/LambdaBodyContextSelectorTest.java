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

import org.junit.jupiter.api.Test;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.language.classes.JMethod;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;

/**
 * A k-limiting selector has lambda body contexts only if it overrides
 * {@link ContextSelector#selectLambdaBodyContext} itself.
 */
class LambdaBodyContextSelectorTest {

    /** A selector that puts every method under the empty context. */
    private static class EmptySelector extends KLimitingSelector<Object> {

        EmptySelector(int k, int hk) {
            super(k, hk);
        }

        @Override
        public Context selectContext(CSCallSite callSite, JMethod callee) {
            return getEmptyContext();
        }

        @Override
        public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
            return getEmptyContext();
        }
    }

    @Test
    void subclassWithoutOverrideHasNone() {
        LambdaCreation creation = new LambdaCreation(null, null);
        assertNull(new EmptySelector(1, 0).selectLambdaBodyContext(creation, null));
        // what it would answer if it did override
        assertNotNull(new EmptySelector(1, 0).lambdaCreationContext(creation));
        assertNull(new EmptySelector(2, 0).lambdaCreationContext(creation));
        assertNull(new EmptySelector(1, 1).lambdaCreationContext(creation));
    }
}
