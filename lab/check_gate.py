"""Check the gate theorems with Lean 4.12 in memory, without .olean files."""
from pathlib import Path
import argparse
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"
LOCAL = ROOT / ".puzzle_check" / "bin" / "lean.exe"


def bundle(module, seen):
    if module in seen or module == "Init":
        return ""
    if not module.isidentifier():
        raise ValueError("Expected one local Lean module name per import")
    seen.add(module)
    source = (PROOFS / (module + ".lean")).read_text(encoding="utf8")
    lines = source.splitlines(keepends=True)
    imports = []
    if lines and lines[0].strip() == "prelude":
        lines.pop(0)
    while lines and lines[0].startswith("import "):
        imports.append(lines.pop(0).strip()[7:])
    return ("".join(bundle(name, seen) for name in imports) +
            "\n-- " + module + ".lean\n" + "".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=str(LOCAL) if LOCAL.is_file() else shutil.which("lean"))
    parser.add_argument("--general", action="store_true",
                        help="Check the general theorem and its dependencies only.")
    args = parser.parse_args()
    if not args.lean:
        parser.error("Specify the Lean 4.12 executable with --lean")
    seen = set()
    top = "prelude\nimport Init\n" + bundle("GateLink", seen)
    top += "\n#print axioms GateLink.separation\n#print axioms GateTiming.lower\n"
    modules = [] if args.general else [PROOFS / name for name in
                                       ("GateCycles.lean", "GateFour.lean", "GateSmall.lean")]
    jobs = [(" + ".join(sorted(seen)), ["--stdin"], top.encode("utf8"))]
    jobs += [(p.stem, [str(p)], None) for p in modules]
    for name, flags, data in jobs:
        print("Checking", name, flush=True)
        run = subprocess.run([args.lean, "-j1", *flags], input=data, cwd=ROOT)
        if run.returncode:
            sys.exit(run.returncode)


if __name__ == "__main__":
    main()
