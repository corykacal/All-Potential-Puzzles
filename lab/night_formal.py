"""Check the Night Line theorems with Lean 4.12 in memory, without .olean files.

python -B lab/night_formal.py --lean PATH_TO_LEAN

Joins proofs/NightLine.lean, NightGap.lean and NightReach.lean in this order and
prints the axioms of the main theorems. Takes about a minute.
"""
from pathlib import Path
import argparse
import re
import shutil
import subprocess
import sys

PROOFS = Path(__file__).resolve().parents[1] / "proofs"
NAMES = ("NightLine.exact", "NightLine.keys_exact", "NightLine.two_keys", "NightGap.joined",
         "NightReach.far_exact", "NightReach.width_iff", "NightReach.width_exact")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lean", default=shutil.which("lean"))
    args = parser.parse_args()
    if not args.lean:
        parser.error("specify the Lean 4.12 executable with --lean")
    parts = [(PROOFS / f"{name}.lean").read_text(encoding="utf-8")
             for name in ("NightLine", "NightGap", "NightReach")]
    parts.append("".join(f"#print axioms {name}\n" for name in NAMES))
    run = subprocess.run([args.lean, "-j1", "--stdin"], input="\n".join(parts).encode("utf-8"),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = run.stdout.decode("utf-8")
    print(output, end="")
    if run.returncode:
        sys.exit(run.returncode)
    for name in NAMES:
        found = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", output)
        if not found or {x.strip() for x in found[1].split(",")} - STANDARD:
            sys.exit(f"Unexpected axioms for {name}")
    print(len(NAMES), "main theorems checked")


if __name__ == "__main__":
    main()
