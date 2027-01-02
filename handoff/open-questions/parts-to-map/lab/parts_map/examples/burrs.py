"""Turn a solved BurrTools file made of cubes into a parts file.

    python3 -B lab/parts_map/examples/burrs.py FILE.xmpuzzle NAME [problem] [solution]

BurrTools (https://github.com/burr-tools/burr-tools) stores the pieces, the
assembled places and the moves it found. The moves are counted here and written
into `expect`. They are the published answer that the grid solver is compared
with. Nothing else of the file is used.
"""
from __future__ import annotations

import gzip
import itertools
import sys
import xml.etree.ElementTree as ET

from make import HERE, trimmed, CELL
from grid_check import Grid, dump

# rotations in the order of the BurrTools file format (row by row)
TURNS = """1,0,0,0,1,0,0,0,1 1,0,0,0,0,-1,0,1,0 1,0,0,0,-1,0,0,0,-1 1,0,0,0,0,1,0,-1,0
0,0,-1,0,1,0,1,0,0 0,-1,0,0,0,-1,1,0,0 0,0,1,0,-1,0,1,0,0 0,1,0,0,0,1,1,0,0
-1,0,0,0,1,0,0,0,-1 -1,0,0,0,0,-1,0,-1,0 -1,0,0,0,-1,0,0,0,1 -1,0,0,0,0,1,0,1,0
0,0,1,0,1,0,-1,0,0 0,1,0,0,0,-1,-1,0,0 0,0,-1,0,-1,0,-1,0,0 0,-1,0,0,0,1,-1,0,0
0,-1,0,1,0,0,0,0,1 0,0,1,1,0,0,0,1,0 0,1,0,1,0,0,0,0,-1 0,0,-1,1,0,0,0,-1,0
0,1,0,-1,0,0,0,0,1 0,0,-1,-1,0,0,0,1,0 0,-1,0,-1,0,0,0,0,-1 0,0,1,-1,0,0,0,-1,0""".split()
TURNS = [[list(map(int, t.split(",")))[3 * r:3 * r + 3] for r in range(3)] for t in TURNS]


def turn(m, c):
    return tuple(sum(m[r][k] * c[k] for k in range(3)) for r in range(3))


def read(path, problem=0, solution=0):
    raw = open(path, "rb").read()
    if raw[:2] == b"\x1f\x8b":
        raw = gzip.decompress(raw)
    root = ET.fromstring(raw)
    shapes = []
    for v in root.iter("voxel"):
        X, Y, Z = (int(v.attrib[k]) for k in "xyz")
        text, cells, i = v.text, {}, 0
        for ch in text:                     # digits after a mark are colours
            if ch in "#+_":
                if ch != "_":
                    cells[i % X, i // X % Y, i // X // Y] = ch
                i += 1
        assert i == X * Y * Z, (i, X, Y, Z)
        spot = tuple(int(v.attrib.get(k, 0)) for k in ("hx", "hy", "hz"))
        shapes.append((v.attrib.get("name"), cells, spot))
    pr = list(root.iter("problem"))[problem]
    ids = []
    for s in pr.find("shapes"):
        ids += [int(s.attrib["id"])] * int(s.attrib.get("count", s.attrib.get("max", 1)))
    goal = shapes[int(pr.find("result").attrib["id"])][1]
    sol = list(pr.iter("solution"))[solution]
    words = sol.find("assembly").text.split()
    pieces, k = [], 0
    for i in ids:
        if words[k] == "x":
            k += 1
            continue
        *t, r = map(int, words[k:k + 4])
        k += 4
        name, cells, spot = shapes[i]
        m = TURNS[r]
        h = turn(m, spot)
        pieces.append((name, {tuple(a - b + c for a, b, c in zip(turn(m, c), h, t)) for c in cells}))
    union = [c for _, p in pieces for c in p]
    assert len(union) == len(set(union)), "pieces overlap"
    need = {c for c, ch in goal.items() if ch == "#"}
    assert need <= set(union) <= set(goal), "the pieces do not fill the shape"
    sep = sol.find("separation")
    level = len(sep.findall("state")) - 1 if sep is not None else None
    def total(s):
        return len(s.findall("state")) - 1 + sum(total(q) for q in s.findall("separation"))
    return pieces, level, total(sep) if sep is not None else None, root


def main():
    path, name = sys.argv[1:3]
    problem, solution = (int(a) for a in (sys.argv[3:] + ["0", "0"])[:2])
    pieces, level, moves, _ = read(path, problem, solution)
    parts = []
    for n, (label, cells) in enumerate(pieces):
        part = {"name": f"{n} {label}" if label else f"P{n}", "boxes": trimmed(cells, 0)}
        if n == 0:
            part["fixed"] = True
        parts.append(part)
    data = {"name": name, "unit": "um", "note": "Assembled pieces. The first one is held still.",
            "grid": {"cell": CELL, "gap": 0}, "parts": parts, "start": {p["name"]: [0, 0, 0] for p in parts[1:]}, "goal": None,
            "expect": {"mode": "slide", "level": level, "all_moves": moves,
                       "source": f"BurrTools examples/{path.split('/')[-1]}, https://github.com/burr-tools/burr-tools : {level} moves until the first piece or group comes off, {moves} in all"}}
    print(name, [len(c) for _, c in pieces], [len(p["boxes"]) for p in parts], "published level", level, "all", moves)
    g = Grid(data)
    core = HERE.parent / "grid_core"
    got = g.fast(str(core), 3_000_000) if core.exists() else g.solve(limit=300_000)
    print(got)
    got.pop("seconds")
    data["expect"]["grid"] = got
    dump(data, HERE / (name + ".json"))


if __name__ == "__main__":
    main()
