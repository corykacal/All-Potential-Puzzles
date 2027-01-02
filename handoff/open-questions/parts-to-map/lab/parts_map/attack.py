"""Try to prove the map makers of this folder wrong.

    python3 -B attack.py fuzz --engine boxes --count 2000     random puzzles against the separate grid solver
    python3 -B attack.py fuzz --engine slides --count 200     the same for the engine for general shapes
    python3 -B attack.py replay FILE.json MAP.json            check a claimed motion again with other arithmetic
    python3 -B attack.py search FILE.json [--turn] [--shrink 2] [--seconds 60]
                                                              look for a way to a goal that a map calls impossible

fuzz. Every part has corners at small whole numbers, so it is a set of unit cubes and grid_check.py gives the exact
answer for sliding, also for parts of different sizes with real gaps. Goals are drawn from the legal places and from
`out`. A found path is replayed.

replay. Between two way-points all parts move at constant speed. Two convex pieces collide during a step exactly when
the one piece meets the hull of the other piece at both ends, seen from the first. This is decided with whole numbers by
separating planes. It shares no code with the map makers.

search. See attack.cpp: random trees in the space of all shifts and turns, with parts that are smaller by a tiny amount.
Finding nothing proves nothing. Finding a way is a contradiction, and the way is replayed here.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import pathlib
import random
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from grid_check import Grid, dump  # noqa: E402


# ---------- exact overlap of convex pieces ----------

def pieces_of(part):
    out = [[tuple(c) for c in itertools.product((b[0], b[3]), (b[1], b[4]), (b[2], b[5]))] for b in part.get("boxes", [])]
    return out + [[tuple(c) for c in p] for p in part.get("pieces", [])]


def sub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def dot(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
def cross(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def overlap(P, Q):
    """Do the insides of two convex hulls meet? Exact for whole or rational corners.

    The difference body has the origin inside exactly when they do. Grow a simplex of
    difference corners around the origin (exact GJK with a fallback to all planes).
    """
    for k in range(3):
        if max(p[k] for p in P) <= min(q[k] for q in Q) or max(q[k] for q in Q) <= min(p[k] for p in P):
            return False
    # try cheap planes first: faces of both bodies, then edge pairs
    def faces(R):
        seen = set()
        for a, b, c in itertools.combinations(R, 3):
            n = cross(sub(b, a), sub(c, a))
            if n == (0, 0, 0):
                continue
            s = [dot(n, sub(r, a)) for r in R]
            if min(s) >= 0 or max(s) <= 0:
                yield n
    def parted(n):
        a, b = [dot(n, p) for p in P], [dot(n, q) for q in Q]
        return max(a) <= min(b) or max(b) <= min(a)
    for R in (P, Q):
        for n in faces(R):
            if parted(n):
                return False
    dirs = []
    for R in (P, Q):
        d = {}
        for a, b in itertools.combinations(R, 2):
            v = sub(b, a)
            top = max((abs(x) for x in v))
            key = tuple(F(x, top) for x in v)
            key = max(key, tuple(-x for x in key))
            d.setdefault(key, v)
        dirs.append(list(d.values()))
    for a in dirs[0]:
        for b in dirs[1]:
            n = cross(a, b)
            if n != (0, 0, 0) and parted(n):
                return False
    return True


def box_hit(a, b, u, v):
    """Open boxes: does a + u + s v meet b for some 0 <= s <= 1? Exact."""
    lo, hi = F(0), F(1)
    for k in range(3):
        # a.lo + u + s v < b.hi  and  a.hi + u + s v > b.lo
        for c, d in ((b[k + 3] - a[k] - u[k], v[k]), (a[k + 3] + u[k] - b[k], -v[k])):   # s*d < c
            if d == 0:
                if c <= 0:
                    return False
            elif d > 0:
                hi = min(hi, F(c, d))
            else:
                lo = max(lo, F(c, d))
    return lo < hi or (v == (0, 0, 0))


def replay_slides(data, path, far=None):
    """None if the motion is legal, else the first collision."""
    parts = data["parts"]
    start = data.get("start") or {}
    def at(step, p):
        t = step.get(p["name"]) if not p.get("fixed") else None
        if t is None:
            t = start.get(p["name"], [0, 0, 0]) if not p.get("fixed") else [0, 0, 0]
        t = t["shift"] if isinstance(t, dict) else t
        return tuple(F(x) for x in t)
    boxed = all("pieces" not in p for p in parts)
    first = {p["name"]: at({}, p) for p in parts}
    if any(at(path[0], p) != first[p["name"]] for p in parts):
        return "the path does not begin at the start"
    shape = {p["name"]: p["boxes"] if boxed else pieces_of(p) for p in parts}
    for n, (a, b) in enumerate(zip(path, path[1:] or path)):
        for p, q in itertools.combinations(parts, 2):
            if p.get("fixed") and q.get("fixed"):
                continue
            u0, u1 = sub(at(a, p), at(a, q)), sub(at(b, p), at(b, q))
            v = sub(u1, u0)
            for A in shape[p["name"]]:
                for B in shape[q["name"]]:
                    if boxed:
                        bad = box_hit(A, B, u0, v)
                    else:
                        sweep = [tuple(x + d for x, d in zip(c, u)) for u in {u0, u1} for c in A]
                        bad = overlap(sweep, B)
                    if bad:
                        return {"step": n, "parts": [p["name"], q["name"]], "pieces": [A, B]}
    return None


# ---------- random puzzles ----------

def random_part(rng, size, most):
    """A connected union of boxes with whole corners."""
    while True:
        boxes = []
        for _ in range(rng.randint(1, most)):
            lo = [rng.randint(0, s - 1) for s in size]
            hi = [rng.randint(a + 1, min(s, a + rng.choice((1, 2, 3, s)))) for a, s in zip(lo, size)]
            boxes.append([*lo, *hi])
        cells = set().union(*({c for c in itertools.product(*(range(b[k], b[k + 3]) for k in range(3)))} for b in boxes))
        seen, todo = set(), [next(iter(cells))]
        while todo:
            c = todo.pop()
            if c in seen:
                continue
            seen.add(c)
            todo += [q for q in (tuple(c[i] + (e if i == k else 0) for i in range(3)) for k in range(3) for e in (1, -1)) if q in cells]
        if seen == cells and len(cells) < size[0] * size[1] * size[2] * .8:
            return boxes, cells


def random_puzzle(rng, k):
    flat = rng.random() < .5
    W = (rng.randint(4, 9), rng.randint(3, 8), 1 if flat else rng.randint(2, 4))
    gone = rng.random() < .3
    walls = [[-1, -1, -1, 0, W[1] + 1, W[2] + 1], [W[0], -1, -1, W[0] + 1, W[1] + 1, W[2] + 1], [-1, -1, -1, W[0] + 1, 0, W[2] + 1],
             [-1, W[1], -1, W[0] + 1, W[1] + 1, W[2] + 1], [-1, -1, -1, W[0] + 1, W[1] + 1, 0], [-1, -1, W[2], W[0] + 1, W[1] + 1, W[2] + 1]]
    solid = set()
    for _ in range(rng.randint(0, 4)):               # blocks inside
        lo = [rng.randrange(s) for s in W]
        b = [*lo, *(rng.randint(a + 1, min(s, a + 3)) for a, s in zip(lo, W))]
        walls.append(b)
        solid |= set(itertools.product(*(range(b[i], b[i + 3]) for i in range(3))))
    if gone:                                         # a door in one wall
        side = rng.choice((0, 1))
        walls[side:side + 1] = [[walls[side][0], -1, -1, walls[side][3], rng.randint(0, W[1] - 1), W[2] + 1],
                                [walls[side][0], W[1] + rng.randint(-1, 0), -1, walls[side][3], W[1] + 1, W[2] + 1]]
        walls = [w for w in walls if all(w[i] < w[i + 3] for i in range(3))]
    used, parts, start = set(solid), [{"name": "Box", "fixed": True, "boxes": walls}], {}
    for i in range(rng.randint(1, 4)):
        for _ in range(60):
            size = (rng.randint(1, min(5, W[0])), rng.randint(1, min(5, W[1])), rng.randint(1, W[2]))
            boxes, cells = random_part(rng, size, 3) if max(size) > 1 and size[0] * size[1] * size[2] > 1 else ([[0, 0, 0, 1, 1, 1]], {(0, 0, 0)})
            spots = [t for t in itertools.product(*(range(w - s + 1) for w, s in zip(W, size)))
                     if not any((c[0] + t[0], c[1] + t[1], c[2] + t[2]) in used for c in cells)]
            if spots:
                t = rng.choice(spots)
                used |= {(c[0] + t[0], c[1] + t[1], c[2] + t[2]) for c in cells}
                parts.append({"name": f"P{i}", "boxes": boxes})
                start[f"P{i}"] = list(t)
                break
    return {"name": f"fuzz_{k}", "unit": "1", "grid": {"cell": 1}, "parts": parts, "start": start, "goal": None}, W


def with_goal(rng, data, W):
    names = list(data["start"])
    if not names:
        return None
    g = Grid(data)
    if rng.random() < .25:
        data["goal"] = {"out": [rng.choice(names)]}
        return data
    for _ in range(300):                             # any legal place, reached or not
        who = rng.sample(names, rng.randint(1, len(names)))
        t = list(g.start)
        for n in names:
            i = g.names.index(n)
            b = g.box[i]
            t[i] = tuple(rng.randint(-b[k][0], W[k] - b[k][1]) for k in range(3))
        if g.legal(tuple(t)):
            data["goal"] = {"in": {n: [list(t[g.names.index(n)])] * 2 for n in who}}
            return data
    return None


def fuzz(args):
    rng = random.Random(args.seed)
    sys.path[:0] = [str(pathlib.Path(p)) for p in args.path]
    engine = __import__(args.engine)
    tally, began = {"same": 0, "solvable": 0, "blocked": 0, "out": 0, "skipped": 0, "places": 0}, time.time()
    k = 0
    while tally["same"] < args.count and time.time() - began < args.seconds:
        k += 1
        data, W = random_puzzle(rng, k)
        data = with_goal(rng, data, W)
        if not data:
            continue
        ref = Grid(data).solve(limit=args.limit, moves=False)
        if ref["solvable"] is None or not ref["complete"]:
            tally["skipped"] += 1
            continue
        try:
            if args.engine == "boxes":
                got = engine.solve(data, ["--limit", 3000000] + (["--map", 20000] if args.map else []), timeout=120)
            else:
                r = subprocess.run([sys.executable, "-B", engine.__file__, write_temp(data), "--json", args.tmp], capture_output=True, text=True, timeout=300)
                got = json.load(open(args.tmp)) if r.returncode == 0 or pathlib.Path(args.tmp).exists() else {"error": r.stderr[-500:]}
                pathlib.Path(args.tmp).unlink(missing_ok=True)
        except (subprocess.TimeoutExpired, RuntimeError, KeyError) as e:
            got = {"error": str(e)[-300:]}
        bad = None
        if got.get("solvable") != ref["solvable"]:
            bad = f"engine {got.get('solvable')} {got.get('error', '')}, grid {ref['solvable']}"
        elif got.get("path") and args.engine == "boxes":
            hit = replay_slides(data, got["path"])
            if hit:
                bad = f"the path collides: {hit}"
            elif "in" in data["goal"]:
                end = got["path"][-1]
                if any(not lo[i] <= end[n][i] <= hi[i] for n, (lo, hi) in data["goal"]["in"].items() for i in range(3)):
                    bad = f"the path ends at {end}"
        whole = got.get("grid", {})
        if not bad and args.map and whole.get("places", -1) > 0 and not ref["falls_apart"] and whole.get("pitch") and set(whole["pitch"]) <= {0, 1}:
            tally["places"] += 1
            if whole["places"] != ref["placements"]:
                bad = f"places: engine {whole['places']}, grid {ref['placements']}"
        if bad:
            out = pathlib.Path(args.keep) / f"contradiction_{args.engine}_{args.seed}_{k}.json"
            out.parent.mkdir(parents=True, exist_ok=True)
            dump(data, out)
            print("CONTRADICTION", bad, out, flush=True)
            tally["bad"] = tally.get("bad", 0) + 1
            if tally["bad"] > 10:
                break
            continue
        tally["same"] += 1
        tally["solvable" if ref["solvable"] else "blocked"] += 1
        tally["out"] += "out" in data["goal"]
    print(json.dumps({"engine": args.engine, "seed": args.seed, "drawn": k, **tally, "seconds": round(time.time() - began, 1)}))
    return tally.get("bad", 0)


def write_temp(data):
    f = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False)
    json.dump(data, f)
    f.close()
    return f.name


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    s = ap.add_subparsers(dest="job", required=True)
    f = s.add_parser("fuzz")
    f.add_argument("--engine", default="boxes", choices=["boxes", "slides"])
    f.add_argument("--path", nargs="*", default=[])
    f.add_argument("--count", type=int, default=1000)
    f.add_argument("--seed", type=int, default=1)
    f.add_argument("--seconds", type=float, default=600)
    f.add_argument("--limit", type=int, default=20000)
    f.add_argument("--map", action="store_true", help="also compare the number of whole places")
    f.add_argument("--keep", default="contradictions")
    f.add_argument("--tmp", default="/tmp/attack_map.json")
    r = s.add_parser("replay")
    r.add_argument("file")
    r.add_argument("map")
    a = ap.parse_args()
    if a.job == "fuzz":
        sys.exit(1 if fuzz(a) else 0)
    if a.job == "replay":
        hit = replay_slides(json.load(open(a.file)), json.load(open(a.map))["path"])
        print("legal" if hit is None else f"collision {hit}")
        sys.exit(hit is not None)


if __name__ == "__main__":
    main()
