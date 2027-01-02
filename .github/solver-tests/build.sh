#!/usr/bin/env bash
# Compiles the solver, its tests and the program that runs them, and writes the class path to build/solver-tests/run-classpath.txt.
# PYTHON names the Python to use. SIDE=25 puts a copy of InvokeDynamicAnalysis first that leaves this plug-in out.
set -euo pipefail
export MSYS_NO_PATHCONV=1 # Git Bash on Windows leaves class paths as they are
separator=:; [ "${OS:-}" != Windows_NT ] || separator=';'
out=build/solver-tests
mkdir -p "$out/runner"
./gradlew --no-daemon --console=plain --init-script .github/solver-tests/classpath.init.gradle.kts solverTestClasspath
classpath=$(cat "$out/classpath.txt")
javac --release 17 -proc:none -encoding UTF-8 -d "$out/runner" -cp "$classpath" .github/solver-tests/RunTests.java
first=$out/runner
if [ "${SIDE:-17}" = 25 ]; then
  "${PYTHON:-python3}" .github/solver-tests/leave_out_plugin.py "$out/plugin-source"
  mkdir -p "$out/plugin"
  javac --release 17 -proc:none -nowarn -encoding UTF-8 -d "$out/plugin" -cp "$classpath" "$out/plugin-source/InvokeDynamicAnalysis.java"
  first=$out/plugin$separator$first
fi
printf '%s' "$first$separator$classpath" > "$out/run-classpath.txt"
