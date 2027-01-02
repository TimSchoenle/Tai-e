"""Runs the tests of the solver one class at a time and judges them. Run it in the root of the repository.

solver_tests.py plan <classes>                       splits the classes (one name a line) into PARTS jobs, by the seconds of seconds.tsv
solver_tests.py run <part> <number> <java home> <class path>   runs the classes of one job, prints and hands on one line per class
solver_tests.py table <plan>                         the table of all classes; ends 1 if something needs a look.
                                                     The results are in the variables RESULT_0, RESULT_1, ...

Every class ends with one verdict:
  green       every case that ran passed
  red         a case failed that known.tsv does not name
  known       only cases failed that known.tsv names, each with the text given there
  known gone  a case that known.tsv names did not fail as described there: take the row out, or look why
  none ran    no case ran; only good if known.tsv says so
  no result   ended for lack of time or memory, or never begun
  left out    left-out.tsv says why
Green and known are good. Left out is not checked: it makes nothing red, and the last line says how many there are."""
import fnmatch
import json
import os
import re
import signal
import subprocess
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PARTS = 18  # as many as the workflow has results
SIDES = ("17", "25")
HEAP = os.environ.get("HEAP", "12g")  # the machine has 16 GB; solving needs some beside the heap
JOB_SECONDS = int(os.environ.get("JOB_SECONDS", 18_000))  # before the time limit of the job, so that its results are handed on
CLASS_SECONDS = int(os.environ.get("CLASS_SECONDS", 3_600))  # a class measured to need more gets three times what it needed
UNKNOWN_SECONDS = 300
GOOD = ("green", "known", "left out")
PREFIX = "pascal.taie."


def table(name):
    """The rows of a file beside this one: tabs between, # before remarks."""
    with open(os.path.join(HERE, name), encoding="utf8") as file:
        return [line.rstrip("\n").split("\t") for line in file if line.strip() and not line.startswith("#")]


def measured():
    return {(name, side): int(seconds) for name, *both in table("seconds.tsv") for side, seconds in zip(SIDES, both) if seconds != "-"}


def hand_on(name, text):
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf8", newline="\n") as file:
            file.write(f"{name}<<END_OF_{name}\n{text}\nEND_OF_{name}\n")
    else:
        print(f"{name}={text}")


def plan(path):
    with open(path, encoding="utf8") as file:
        found = [line.strip().removeprefix(PREFIX) for line in file if line.strip()]
    only = os.environ.get("ONLY", "").split()  # for a trial: some classes instead of all
    found = [name for name in found if not only or name in only]
    seconds, left = measured(), {side: {} for side in SIDES}
    for pattern, sides, why in table("left-out.tsv"):
        hit = fnmatch.filter(found, pattern)
        if not hit and not only:
            sys.exit(f"REFUSED: no class fits {pattern} of left-out.tsv")
        for side in sides.split(","):
            left[side].update(dict.fromkeys(hit, why))
    work = {side: [name for name in found if name not in left[side]] for side in SIDES}
    cost = {(name, side): seconds.get((name, side), UNKNOWN_SECONDS) + 5 for side in SIDES for name in work[side]}
    whole = {side: sum(cost[name, side] for name in work[side]) for side in SIDES}
    share = min(max(round(PARTS * whole["17"] / (sum(whole.values()) or 1)), 1), PARTS - 1)
    parts = []
    for side, count in zip(SIDES, (share, PARTS - share)):
        own = [{"java": side, "seconds": 0, "classes": []} for _ in range(count)]
        for name in sorted(work[side], key=lambda name: -cost[name, side]):
            least = min(own, key=lambda part: part["seconds"])
            least["classes"].append(name)
            least["seconds"] += cost[name, side]
        parts += own
    first = {name for name, in table("first.tsv")}
    if first - set(found) and not only:
        sys.exit(f"REFUSED: no class is called {min(first - set(found))}, which first.tsv names")
    for part in parts:  # then short ones first: if the time of the job runs out, one class has no result and not many
        part["classes"].sort(key=lambda name: (name not in first, cost[name, part["java"]]))
    for number, part in enumerate(parts):
        print(f"part {number}: Java {part['java']}, {len(part['classes'])} classes, about {part['seconds'] // 60} min")
    longest = max(part["seconds"] for part in parts)
    if longest * 2 > JOB_SECONDS:
        sys.exit(f"REFUSED: a job of {longest // 60} min does not fit if the machine is half as fast; raise PARTS here and the results in the workflow")
    text = json.dumps({"found": len(found), "left": left, "parts": parts}, separators=(",", ":"))
    if len(text) > 120_000:
        sys.exit(f"REFUSED: the plan has {len(text)} characters, more than one variable holds")
    hand_on("plan", text)
    jobs = [{"part": number, "java": part["java"]} for number, part in enumerate(parts) if part["classes"]]
    hand_on("matrix", json.dumps(sorted(jobs, key=lambda job: -int(job["java"]))))  # Java 25 begins


def judge(name, side, lines):
    """(verdict, reason, counts) of a class that came to its end."""
    cases = [(line.split("\t") + ["", ""])[:3] for line in lines if line != "END"]
    counts = Counter(status for status, _, _ in cases)
    failed = [(case, text) for status, case, text in cases if status == "FAILED"]
    if any("OutOfMemoryError" in text for _, text in failed):
        return "no result", f"more than {HEAP} of heap", counts
    rows = [(case, text, why) for who, case, sides, text, why in table("known.tsv") if who == name and side in sides.split(",")]
    if not counts["SUCCESSFUL"] and not failed:
        why = next((why for case, _, why in rows if case == "none ran"), None)
        return ("known" if why else "none ran"), why or next((text for _, _, text in cases if text), "no case"), counts
    fits = {(case, text): next((row for row in rows if row[0] == case and row[1] in text), None) for case, text in failed}
    new = [f"{case}: {text[:160]}" for (case, text), row in fits.items() if row is None]
    if new:
        return "red", " || ".join(new[:3]) + (f" || and {len(new) - 3} more" if len(new) > 3 else ""), counts
    gone = [case for case, _, _ in rows if case not in {row[0] for row in fits.values()}]
    if gone:
        return "known gone", "did not fail: " + ", ".join(gone), counts
    if failed:
        return "known", "; ".join(dict.fromkeys(row[2] for row in fits.values())), counts
    return "green", "", counts


def stop(program):
    """Ends the program and what it started."""
    if os.name == "nt":
        subprocess.run(["taskkill", "/F", "/T", "/PID", str(program.pid)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
    else:
        os.killpg(program.pid, signal.SIGKILL)


def run_class(name, side, java, classpath, limit):
    os.makedirs("build/solver-tests/results", exist_ok=True)
    result, log = (f"build/solver-tests/results/{name}.{kind}" for kind in ("txt", "log"))
    if os.path.exists(result):
        os.remove(result)
    with open(log, "w", encoding="utf8") as out:
        program = subprocess.Popen([f"{java}/bin/java", "-ea", f"-Xmx{HEAP}", "-XX:+UseSerialGC", "-XX:+ExitOnOutOfMemoryError", "-Djava.awt.headless=true",
                                    "-cp", classpath, "RunTests", "run", PREFIX + name, result], stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = program.wait(limit)
        except subprocess.TimeoutExpired:
            stop(program)
            program.wait()
            return "no result", f"not ready after {limit // 60} min", Counter(), log
    lines = []
    if os.path.exists(result):
        with open(result, encoding="utf8") as file:
            lines = [line.rstrip("\n") for line in file]
    if not lines or lines[-1] != "END":
        return "no result", f"more than {HEAP} of heap" if code == 3 else f"the program ended with {code} before its last case", Counter(), log
    return *judge(name, side, lines), log


def run(path, number, java, classpath):
    with open(path, encoding="utf8") as file:
        part = json.load(file)
    begin, seconds, rows = time.monotonic(), measured(), []
    for name in part["classes"]:
        started, left = time.monotonic(), int(JOB_SECONDS - (time.monotonic() - begin))
        if left < 60:
            verdict, why, counts, log = "no result", "no time left in its job", Counter(), None
        else:
            limit = max(CLASS_SECONDS, 3 * seconds.get((name, part["java"]), 0))
            verdict, why, counts, log = run_class(name, part["java"], java, classpath, min(limit, left))
        spent = int(time.monotonic() - started)
        other = ", ".join(f"{counts[status]} {word}" for status, word in (("FAILED", "failed"), ("ABORTED", "broke off by their own condition"), ("SKIPPED", "skipped")) if counts[status])
        print(f"{verdict.upper():10} {name} {spent} s, {counts['SUCCESSFUL']} passed{other and ', ' + other}{why and ': ' + why}", flush=True)
        if verdict not in GOOD and log:
            with open(log, encoding="utf8", errors="replace") as file:
                print("::group::the end of its output", *file.read().splitlines()[-80:], "::endgroup::", sep="\n", flush=True)
        rows.append("\t".join((name, part["java"], verdict, str(spent), str(counts["SUCCESSFUL"]), re.sub(r"\s+", " ", "; ".join(filter(None, (other, why))))[:300])))
    hand_on(f"result_{number}", "\n".join(rows))


def show(path):
    with open(path, encoding="utf8") as file:
        whole = json.load(file)
    told, wrong = {}, []
    for number in range(PARTS):
        for line in os.environ.get(f"RESULT_{number}", "").splitlines():
            name, side, verdict, spent, passed, why = (line.split("\t") + [""])[:6]
            if (name, side) in told:
                wrong.append(f"{name}, Java {side}: two results")
            told[name, side] = verdict, spent, passed, why
    planned = [(name, part["java"]) for part in whole["parts"] for name in part["classes"]]
    wrong += [f"{name}, Java {side}: a result that no job was asked for" for name, side in told if (name, side) not in set(planned)]
    rows = {key: told.get(key, ("no result", "0", "0", "its job handed on nothing")) for key in planned}
    for side in SIDES:
        rows.update({(name, side): ("left out", "0", "0", why) for name, why in whole["left"][side].items()})
        shown = sum(key[1] == side for key in rows)
        if shown != whole["found"]:
            wrong.append(f"Java {side}: {whole['found']} classes found, {shown} in the table")
    bad = {key: row for key, row in rows.items() if row[0] not in GOOD}

    def lines(some):
        cell = lambda text: text.replace("|", "\\|").replace("<", "&lt;")
        return ["| Class | Java | Verdict | Seconds | Passed | Reason |", "|---|---|---|---|---|---|"] + [
            f"| {name} | {side} | {row[0]} | {row[1]} | {row[2]} | {cell(row[3])} |" for (name, side), row in sorted(some.items())]

    text = ["## Tests of the solver", "Java 17 runs on Linux, Java 25 on Windows: the solver knows the native methods of Java 25 for Windows only.",
            "On Java 25 the plug-in InvokeDynamicAnalysis is left out, as with `handle-invokedynamic:false`.", "",
            "| Java | " + " | ".join(words := ("green", "known", "red", "known gone", "none ran", "no result", "left out")) + " | found |", "|---" * (len(words) + 2) + "|"]
    for side in SIDES:
        counts = Counter(row[0] for key, row in rows.items() if key[1] == side)
        text.append(f"| {side} | " + " | ".join(str(counts[word]) for word in words) + f" | {whole['found']} |")
    text += ["", "**Needs a look**" if bad or wrong else "**What was checked is good**", *(f"- {line}" for line in wrong), ""]
    if bad:
        text += lines(bad)
    text += ["", "<details><summary>All classes</summary>", "", *lines({key: row for key, row in rows.items() if row[0] != "left out"}), "", "</details>", ""]
    text += ["<details><summary>Left out, not checked</summary>", "", *lines({key: row for key, row in rows.items() if row[0] == "left out"}), "", "</details>", ""]
    text.append("**Not checked: " + ", ".join(f"{len(whole['left'][side])} of {whole['found']} classes on Java {side}" for side in SIDES) + "**")
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf8") as file:
            file.write("\n".join(text) + "\n")
    print("\n".join(text))
    sys.exit(bool(bad or wrong))


{"plan": plan, "run": run, "table": show}[sys.argv[1]](*sys.argv[2:])
