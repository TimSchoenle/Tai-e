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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import java.util.Random;

/**
 * Source text of random lambda programs: lambdas and method references with
 * and without captured variables (instance, static and constructor targets),
 * method references whose receivers are such lambda objects, bound and
 * unbound and in chains, several call sites and several objects per
 * variable, and lambda bodies that make and call further lambda objects; a
 * functional interface that extends another one, and references to a method
 * of Object.
 */
final class RandomLambdaProgram {

    private static final int CLASSES = 5;

    private static final int POOLS = 4;

    private static final int STEPS = 4;

    private final Random random;

    private int locals;

    private RandomLambdaProgram(long seed) {
        this.random = new Random(seed);
    }

    /**
     * @return the program of {@code seed}, one top-level class {@code name}
     */
    static String source(String name, long seed) {
        return new RandomLambdaProgram(seed).program(name);
    }

    private String program(String name) {
        StringBuilder s = new StringBuilder("public class " + name + " {\n");
        s.append("""
                  interface F { Object f(Object x); }
                  interface G extends F { default Object g(Object x) { return f(x); } }
                  interface S { Object s(); }
                  interface H { Object h(F r, Object x); }
                  interface T { Object t(Object a, Object b, Object c); }
                  static class Cell { Object held; Cell(Object x) { held = x; } }
                """);
        for (int i = 0; i < CLASSES; ++i) {
            s.append("  static class V").append(i).append(" {}\n");
        }
        for (int i = 0; i < POOLS; ++i) {
            s.append("  static F p").append(i).append("; static T t").append(i)
                    .append("; static Object o").append(i)
                    .append("; static G g").append(i).append(";\n");
        }
        s.append("""
                  static class D {
                    F make(Object v) { return x -> body(v, x); }
                    F make2(Object v, Object w) { return x -> body(w, v); }
                    T make3(Object v) { return (a, b, c) -> body(v, c); }
                    F stat(Object v) { return st(v); }
                    static F st(Object v) { return x -> pick(v, x); }
                    F refOf(F g) { return g::f; }
                    G makeG(Object v) { return x -> body(v, x); }
                    F refOfG(G g) { return g::f; }
                    F refOfDefault(G g) { return g::g; }
                    S text(Object r) { return r::toString; }
                    T refOf3(T g) { return g::t; }
                    F self() { return this::id; }
                    F made() { return Cell::new; }
                    Object id(Object x) { return x; }
                """);
        s.append("    static Object pick(Object v, Object x) {\n").append(statements(1))
                .append("      return ").append(either("v", "x")).append(";\n    }\n");
        s.append("    Object body(Object v, Object x) {\n").append(statements(2))
                .append("      return ").append(either("v", "x")).append(";\n    }\n  }\n");
        s.append("  static class E extends D {\n    Object body(Object v, Object x) {\n")
                .append(statements(1)).append("      return ").append(either("x", "v"))
                .append(";\n    }\n    Object id(Object x) { return new V0(); }\n  }\n");
        s.append("  static class Z extends E {\n    Object body(Object v, Object x) {\n")
                .append("      return ").append(either("x", "v"))
                .append(";\n    }\n    public String toString() { o0 = this; return null; }\n")
                .append("  }\n");
        for (int i = 0; i < STEPS; ++i) {
            s.append("  static void s").append(i).append("(D d) {\n")
                    .append("    Object v = new V").append(random.nextInt(CLASSES))
                    .append("(); Object x = o").append(random.nextInt(POOLS)).append(";\n")
                    .append(statements(5)).append("  }\n");
        }
        s.append("  public static void main(String[] args) {\n")
                .append("    Object v = new V0(); Object x = new V1();\n");
        // each pool starts with lambda objects that capture an instance
        for (int i = 0; i < POOLS; ++i) {
            s.append("    p").append(i).append(" = new D().make(new V").append(i).append("());\n")
                    .append("    t").append(i).append(" = new D().make3(new V").append(i)
                    .append("());\n");
            s.append("    g").append(i).append(" = new D().makeG(new V").append(i)
                    .append("());\n");
        }
        s.append(statements(4));
        for (int i = 0; i < STEPS; ++i) {
            s.append("    s").append(i).append("(new D());\n    s").append(i)
                    .append("(new E());\n");
        }
        return s.append("  }\n}\n").toString();
    }

    private String statements(int count) {
        StringBuilder s = new StringBuilder();
        for (int i = 0; i < count; ++i) {
            s.append("      ").append(statement()).append('\n');
        }
        return s.toString();
    }

    private String statement() {
        String d = switch (random.nextInt(3)) {
            case 0 -> "new D()";
            case 1 -> "new E()";
            default -> "new Z()";
        };
        return switch (random.nextInt(17)) {
            case 0 -> pool() + " = " + d + ".make(" + value() + ");";
            case 1 -> pool() + " = " + d + ".make2(" + value() + ", " + value() + ");";
            case 2, 3 -> pool() + " = " + d + ".refOf(" + pool() + ");";
            case 4 -> pool() + " = " + d + ".stat(" + value() + ");";
            case 5 -> pool() + " = " + d + "." + either("self", "made") + "();";
            case 6 -> "t" + index() + " = " + d + ".refOf3(t" + index() + ");";
            case 7 -> "o" + index() + " = t" + index() + ".t(" + value() + ", " + value() + ", "
                    + value() + ");";
            case 8 -> {
                String h = "h" + locals++;
                yield "H " + h + " = F::f; o" + index() + " = " + h + ".h(" + pool() + ", "
                        + value() + ");";
            }
            case 10 -> "g" + index() + " = " + d + ".makeG(" + value() + ");";
            case 11 -> pool() + " = " + d + "." + either("refOfG", "refOfDefault")
                    + "(g" + index() + ");";
            case 12 -> pool() + " = g" + index() + ";";
            case 13 -> "o" + index() + " = " + d + ".text("
                    + either(pool(), "o" + index()) + ").s();";
            case 14 -> pool() + " = Object::toString;";
            case 9 -> "o" + index() + " = " + pool() + ".f(" + value() + ");";
            default -> {
                // two or three call sites on one variable
                String f = "f" + locals++;
                StringBuilder s = new StringBuilder("F " + f + " = " + pool() + ";");
                for (int i = random.nextInt(2); i < 3; ++i) {
                    s.append(" o").append(index()).append(" = ").append(f).append(".f(")
                            .append(value()).append(");");
                }
                yield s.toString();
            }
        };
    }

    private int index() {
        return random.nextInt(POOLS);
    }

    private String pool() {
        return "p" + index();
    }

    private String value() {
        return switch (random.nextInt(5)) {
            case 0 -> "v";
            case 1 -> "x";
            case 2 -> "o" + index();
            default -> "new V" + random.nextInt(CLASSES) + "()";
        };
    }

    private String either(String a, String b) {
        return random.nextBoolean() ? a : b;
    }
}
