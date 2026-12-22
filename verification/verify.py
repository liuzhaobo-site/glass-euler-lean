"""Build and replay the complete local project with the pinned Lean toolchain."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
LOG = Path(".verification")
LOG.mkdir(exist_ok=True)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REBUILT = "Glass.Green12.rebuilt_main"
ORIGINAL = "Glass.Submission12.all_main"
steps = []


def require(test, message):
    if not test:
        raise SystemExit("FAIL " + str(message))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(label, *command):
    print(f"[{label}] {' '.join(command)}", flush=True)
    path = LOG / (label + ".log")
    start = time.monotonic()
    with path.open("wb") as out:
        rc = subprocess.run(command, stdout=out, stderr=subprocess.STDOUT).returncode
    steps.append(dict(command=command, exit=rc, seconds=round(time.monotonic()-start, 2)))
    (LOG / "commands.json").write_text(json.dumps(steps, indent=2), encoding="utf8")
    output = path.read_text(encoding="utf8")
    if rc:
        print(output[-4000:])
        raise SystemExit(f"FAIL {label} exited with {rc}. See {path}")
    return output


def closure(graph, root):
    seen, todo = set(), [root]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        require(name in graph, f"unresolved local declaration {name}")
        seen.add(name)
        todo.extend(graph[name])
    return seen


def verify():
    blocked = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|ofReduceBool|ofReduceNat|opaque|partial\s+def)\b|#eval")
    files = sorted([*Path().glob("*.lean"), *Path("Paper").rglob("*.lean"),
                    *Path("Next").rglob("*.lean"), *Path("Recheck").rglob("*.lean")])
    modules = {".".join(p.with_suffix("").parts) for p in files}
    require(len(modules) == len(files) == 1848, "unexpected local source inventory")
    for path in files:
        hit = blocked.search(path.read_text(encoding="utf-8-sig"))
        require(not hit, f"{path} contains {hit}")
    (LOG / "modules.txt").write_bytes(("".join(m+"\n" for m in sorted(modules))).encode())
    tracked = files + list(Path("verification").glob("*.lean")) + [
        Path(x) for x in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]]
    before = {p.as_posix(): digest(p) for p in tracked}
    (LOG / "sources.json").write_text(json.dumps(before, indent=2), encoding="utf8")
    require("version 4.35.0," in run("version", "lake", "env", "lean", "--version"), "unexpected Lean version")
    run("build", "lake", "build", "GlassEuler")
    lock = json.loads(Path("lake-manifest.json").read_text(encoding="utf8"))
    revisions = {}
    for dep in lock["packages"]:
        path = Path(lock["packagesDir"]) / dep["name"]
        rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        require(rev == dep["rev"], f"dependency mismatch in {path}")
        revisions[dep["name"]] = rev
    objects = [Path(".lake/build/lib/lean") / p.with_suffix(".olean") for p in files]
    artifacts = {p.as_posix(): digest(p) for p in objects}
    (LOG / "objects.json").write_text(json.dumps(artifacts, indent=2), encoding="utf8")

    def lean(name):
        return run(name, "lake", "env", "lean", "verification/"+name+".lean")

    statements = lean("Statements")
    requested = set(re.findall(r"^#print axioms (\S+)", Path("verification/Statements.lean").read_text(encoding="utf8"), re.M))
    found = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", statements, re.M))
    require(len(requested) == 39 and requested == set(found), "missing axiom output")
    for name, axioms in found.items():
        require(set(axioms.split(", ")) <= STANDARD, f"{name} uses {axioms}")

    trace = {}
    for line in lean("Trace").splitlines():
        if line.startswith("NODE|"):
            _, mod, name, unsafe, partial, edges = line.split("|")
            trace[name] = edges.split(",") if edges else []
    independent = closure(trace, REBUILT)
    for suffix in [".standalone", ".cap_samples", ".rebuilt_trials", ".charge_law", ".issued_comparison"]:
        require(any(n.endswith(suffix) for n in independent), f"missing {suffix}")
    require(ORIGINAL not in independent, "the reconstructed proof uses the original final result")

    seen, skipped, graph, thms = set(), set(), {}, set()
    audit = lean("Audit")
    for line in audit.splitlines():
        if line.startswith("MODULE|"):
            seen.add(line.split("|")[1])
        elif line.startswith("SKIPPED|"):
            skipped.add(line.split("|")[2])
        elif line.startswith("CHECK|"):
            _, mod, kind, name, axioms, edges = line.split("|")
            graph[name] = edges.split(",") if edges else []
            if kind == "thm":
                thms.add(name)
    require(seen == modules and "TOTAL|" in audit, f"incomplete module audit {seen ^ modules}")
    require(requested <= thms, f"missing theorems {requested - thms}")
    require(all(n.endswith("._unsafe_rec") for n in skipped), f"unexpected skipped item {skipped}")
    sizes = {}
    for name in requested:
        deps = closure(graph, name)
        require(not (deps & skipped), f"{name} uses a skipped implementation")
        if name == REBUILT:
            require(deps == independent, "reconstructed dependency graphs disagree")
        sizes[name] = len(deps)
    replay = lean("Replay")
    require("PASS Lean kernel replay" in replay and f"modules={len(files)} " in replay, "incomplete replay")
    for path, sha in {**before, **artifacts}.items():
        require(digest(Path(path)) == sha, f"file changed during verification {path}")
    summary = dict(modules=len(files), declarations=len(graph), theorems=len(thms),
                   axiom_checks=len(requested), skipped=sorted(skipped), closures=sizes,
                   dependencies=revisions, kernel=replay.strip())
    (LOG / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True), encoding="utf8")
    print(replay.strip())
    print(f"PASS {len(files)} modules, {len(thms)} theorems, {len(requested)} explicit axiom reports")


if __name__ == "__main__":
    verify()
