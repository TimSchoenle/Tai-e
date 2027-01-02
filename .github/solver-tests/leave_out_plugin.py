"""leave_out_plugin.py <folder>   Writes a copy of InvokeDynamicAnalysis whose useMethodHandle() answers false.

On Java 25 this plug-in stops at class files of the Java library: it asks a method handle of a field for its method. Solving with
handle-invokedynamic:false does not use it. Most tests switch it on, though they test something else, and would show nothing but that
fault. PointerAnalysis adds the plug-in only if useMethodHandle() says so; with this copy first on the class path it is left out
everywhere. Refuses if the code is no longer as described here."""
import pathlib
import re
import sys

MAIN = pathlib.Path("src/main/java/pascal/taie/analysis/pta")
solve = (MAIN / "PointerAnalysis.java").read_text(encoding="utf8")
if solve.count("new InvokeDynamicAnalysis(") != 1 or not re.search(
        r'if \(options\.getBoolean\("handle-invokedynamic"\) &&\s+InvokeDynamicAnalysis\.useMethodHandle\(\)\) \{\s+'
        r"plugin\.addPlugin\(new InvokeDynamicAnalysis\(\)\);", solve):
    sys.exit("REFUSED: PointerAnalysis adds InvokeDynamicAnalysis in another way than expected")
plugin = (MAIN / "plugin/invokedynamic/InvokeDynamicAnalysis.java").read_text(encoding="utf8")
changed, count = re.subn(r"(public static boolean useMethodHandle\(\) \{\n).*?(\n    \}\n)", r"\1        return false;\2", plugin, flags=re.S)
if count != 1:
    sys.exit("REFUSED: InvokeDynamicAnalysis has no method useMethodHandle() as expected")
folder = pathlib.Path(sys.argv[1])
folder.mkdir(parents=True, exist_ok=True)
(folder / "InvokeDynamicAnalysis.java").write_text(changed, encoding="utf8", newline="\n")
print("InvokeDynamicAnalysis is left out")
