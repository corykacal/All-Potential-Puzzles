"""Front end of the box engine: reads a parts file, runs boxes.cpp, prints or saves the map.

    python -B lab/parts_map/boxes.py FILE.json [--out MAP.json] [--critical] [--certificate FILE]
        [--gap E] [--map N] [--limit ROOMS] [--ladder LO HI STEPS] [--plane xy] [--raw]

Every part must be a union of axis-parallel boxes. They may overlap. A gap E means that every face of every
part lies E further inside. It may be a fraction such as 25/2, and below zero the parts grow.
--critical finds the smallest such E at which the goal can be reached.
--map N lists rooms, stops and links, and looks at no more than N places for the fewest slides (default 20000, 0 = off).
--plane xy keeps all parts at their height. The same can be written into the file as "axes": ["x", "y"].

The parts file is turned into plain text for the C++ program. Each part is first replaced by the list of all largest
boxes that fit into it. Then pulling in every box is the same as pulling in every face of the part.
"""
import argparse
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from bisect import bisect_left, bisect_right
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def boxes_of(part):
    out = [tuple(b) for b in part.get("boxes", [])]
    for corners in part.get("pieces", []):
        lo = [min(c[k] for c in corners) for k in range(3)]
        hi = [max(c[k] for c in corners) for k in range(3)]
        if {tuple(c) for c in corners} != set(itertools.product(*zip(lo, hi))):
            raise SystemExit(f"{part['name']} has a piece that is not a box. Use slides.py for other shapes.")
        out.append((*lo, *hi))
    for b in out:
        if any(int(x) != x for x in b) or any(b[k] >= b[k + 3] for k in range(3)):
            raise SystemExit(f"{part['name']} has a bad box {b}")
    return sorted(set(out))


def largest_boxes(boxes):
    """All boxes inside the union that fit into no larger one."""
    cuts = [sorted({b[k] for b in boxes} | {b[k + 3] for b in boxes}) for k in range(3)]
    n = [len(c) - 1 for c in cuts]
    layers = [[0] * n[1] for _ in range(n[0])]      # bit z of layers[x][y]: the small cell is filled
    for b in boxes:
        r = [(bisect_left(cuts[k], b[k]), bisect_left(cuts[k], b[k + 3])) for k in range(3)]
        bits = (1 << r[2][1]) - (1 << r[2][0])
        for x in range(*r[0]):
            for y in range(*r[1]):
                layers[x][y] |= bits
    found = set()
    for x0 in range(n[0]):
        rows = [-1] * n[1]
        for x1 in range(x0, n[0]):
            rows = [a & b for a, b in zip(rows, layers[x1])]
            for y0 in range(n[1]):
                bits = -1
                for y1 in range(y0, n[1]):
                    bits &= rows[y1]
                    if not bits:
                        break
                    z, rest = 0, bits
                    while rest:
                        while not rest & 1:
                            rest >>= 1
                            z += 1
                        z1 = z
                        while rest & 1:
                            rest >>= 1
                            z1 += 1
                        mask = (1 << z1) - (1 << z)
                        grows = ((x0 and all(layers[x0 - 1][y] & mask == mask for y in range(y0, y1 + 1)))
                                 or (x1 + 1 < n[0] and all(layers[x1 + 1][y] & mask == mask for y in range(y0, y1 + 1)))
                                 or (y0 and rows[y0 - 1] & mask == mask)
                                 or (y1 + 1 < n[1] and rows[y1 + 1] & mask == mask))
                        if not grows:
                            found.add((cuts[0][x0], cuts[1][y0], cuts[2][z], cuts[0][x1 + 1], cuts[1][y1 + 1], cuts[2][z1]))
                        z = z1
    return sorted(found)


def problem_text(d, plane=None, raw=False):
    """Plain text for boxes.cpp. Returns the text and the part names in order."""
    fixed = [p for p in d["parts"] if p.get("fixed")]
    loose = [p for p in d["parts"] if not p.get("fixed")]
    start = d.get("start") or {}
    base, held = [b for p in fixed for b in boxes_of(p)], fixed[0]["name"] if fixed else None
    if not fixed:                                     # only relative shifts matter: hold the first part still
        if (d.get("goal") or {}).get("in"):
            raise SystemExit("a goal with places needs a fixed part")
        held, t = loose[0]["name"], start.get(loose[0]["name"], [0, 0, 0])
        base = [tuple(b[k] + t[k % 3] for k in range(6)) for b in boxes_of(loose[0])]
        loose = loose[1:]
    names = [held] + [p["name"] for p in loose]
    code = []
    for q in names:
        c = re.sub(r"[^A-Za-z0-9_.-]", "_", q) or "part"
        while c in code:
            c += "_"
        code.append(c)
    axes = plane or "".join(d.get("axes") or "xyz")
    # A flat puzzle in which no part can ever change its height is solved as it stands, in three dimensions.
    out = ["boxes-problem 1", f"free {len(axes)} " + " ".join(str("xyz".index(a)) for a in axes), f"parts {len(names)}"]
    for c, b in zip(code, [base] + [boxes_of(p) for p in loose]):
        b = largest_boxes(b) if b and not raw else b
        out.append(f"part {c} {len(b)}")
        out += [" ".join(map(str, x)) for x in b]
    out.append("start")
    for q in names[1:]:
        t = start.get(q, [0, 0, 0])
        t = t.get("shift", [0, 0, 0]) if isinstance(t, dict) else t
        out.append(" ".join(str(int(x)) for x in t))
    weight = {p["name"]: p.get("shrink", 1) for p in d["parts"]}
    out.append("weights " + " ".join(str(weight.get(q, max([p.get("shrink", 1) for p in fixed], default=1))) for q in names))
    goal = d.get("goal") or {}
    if goal.get("out") == "any":
        goal = {}
    if goal.get("out"):
        if any(q["name"] in goal["out"] for q in fixed[1:]):
            raise SystemExit("only the first fixed part can be named in an out goal")
        out.append(f"goal out {len(goal['out'])} " + " ".join(str(names.index(g)) for g in goal["out"]))
    elif goal.get("in"):
        rows = [(names.index(g), k, lo[k], hi[k]) for g, (lo, hi) in goal["in"].items() for k in range(3)
                if "xyz"[k] in axes and not (lo[k] is None and hi[k] is None)]
        out.append(f"goal in {len(rows)}")
        out += [f"{g} {k} {'-inf' if lo is None else lo} {'inf' if hi is None else hi}" for g, k, lo, hi in rows]
    else:
        out.append("goal none")
    return "\n".join(out) + "\n", names, code


def program():
    """Compile boxes.cpp when it is newer than the last build."""
    src = HERE / "boxes.cpp"
    exe = Path(tempfile.gettempdir()) / f"boxes-{os.getuid() if hasattr(os, 'getuid') else 'user'}-{int(src.stat().st_mtime)}"
    if not exe.exists():
        gcc = shutil.which("g++") or shutil.which("clang++") or sys.exit("a C++17 compiler is needed")
        part = exe.with_suffix(f".{os.getpid()}")
        subprocess.run([gcc, "-O2", "-std=c++17", "-o", str(part), str(src)], check=True)
        part.replace(exe)
    return str(exe)


def solve(d, options=(), plane=None, raw=False, timeout=None):
    text, names, code = problem_text(d, plane, raw)
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        f.write(text)
    try:
        r = subprocess.run([program(), f.name, *map(str, options)], capture_output=True, text=True, timeout=timeout)
    finally:
        os.unlink(f.name)
    if r.returncode:
        raise RuntimeError(r.stderr.strip() or f"boxes stopped with {r.returncode}")
    back = dict(zip(code, names))

    def rename(x):
        if isinstance(x, dict):
            return {back.get(k, k): rename(v) for k, v in x.items()}
        if isinstance(x, list):
            return [back.get(v, v) if isinstance(v, str) else rename(v) for v in x]
        return x
    m = rename(json.loads(r.stdout))
    return {"name": d.get("name"), "unit": d.get("unit"), **m}


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("file")
    p.add_argument("--out")
    p.add_argument("--gap", type=Fraction, default=Fraction(0))
    p.add_argument("--critical", action="store_true")
    p.add_argument("--certificate")
    p.add_argument("--map", type=int, default=20000)
    p.add_argument("--limit", type=int, default=5000000)
    p.add_argument("--ladder", nargs=3, type=int)
    p.add_argument("--plane")
    p.add_argument("--raw", action="store_true", help="use the boxes of the file as they are")
    a = p.parse_args()
    o = ["--limit", a.limit]
    if a.gap:
        o.append(f"--gap={a.gap}".split("=")[0]); o.append(f"{a.gap.numerator}/{a.gap.denominator}")
    o += ["--critical"] * a.critical + (["--map", a.map] if a.map else []) + (["--certificate", a.certificate] if a.certificate else [])
    o += ["--ladder", *a.ladder] if a.ladder else []
    m = solve(json.loads(Path(a.file).read_text()), o, a.plane, a.raw)
    if a.out:
        Path(a.out).write_text(json.dumps(m, indent=1) + "\n")
        m = {k: v for k, v in m.items() if k not in ("stops", "links", "path")}
    print(json.dumps(m, indent=None if not a.out else 1))


if __name__ == "__main__":
    main()
