"""Write the bench examples whose answers are known.

Every example is a parts file for this folder. Most parts are made of cubes of
10 mm. `gap` is the gap between two neighbouring cells in micrometres. Every
outer face is pulled in by half of it, walls included.

    python3 -B lab/parts_map/examples/make.py          writes all files
    python3 -B lab/parts_map/examples/make.py hook     only names that contain `hook`
"""
from __future__ import annotations

import importlib.util
import itertools
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from grid_check import Grid, dump  # noqa: E402

CELL = 10000


def repo():
    for p in HERE.parents:
        if (p / "proofs").is_dir() and (p / "lab" / "check_universal_box.py").exists():
            return p
    for p in (pathlib.Path.home() / "work" / "repo",):
        if p.exists():
            return p
    raise SystemExit("Run this inside the library")


def module(name):
    spec = importlib.util.spec_from_file_location(name, repo() / "lab" / (name + ".py"))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


# ---------- cells to few boxes ----------

def cover(cells):
    """Cover cells by few boxes of cells. Boxes may overlap. Greedy."""
    cells = set(cells)
    cand = set()
    for c in cells:
        for order in itertools.permutations(range(3)):
            lo, hi = list(c), list(c)
            for k in order:
                for e, side in ((1, hi), (-1, lo)):
                    while True:
                        r = [range(lo[a], hi[a] + 1) for a in range(3)]
                        r[k] = [side[k] + e]
                        if all(q in cells for q in itertools.product(*r)):
                            side[k] += e
                        else:
                            break
            cand.add((*lo, *(h + 1 for h in hi)))
    inside = {b: set(itertools.product(*(range(b[k], b[k + 3]) for k in range(3)))) for b in cand}
    left, out = set(cells), []
    while left:
        b = max(inside, key=lambda b: (len(inside[b] & left), len(inside[b]), b))
        out.append(b)
        left -= inside[b]
    # drop boxes that the others cover
    for b in list(out):
        rest = set().union(*(inside[a] for a in out if a != b), set())
        if inside[b] <= rest:
            out.remove(b)
    return out


def trimmed(cells, t, cell=CELL):
    """Boxes of the cells with every outer face pulled in by t.

    Each maximal box of the cover shrinks by t. Where two boxes of the cover only
    touch or cross, the seam between them is added back, so that the part is
    exactly what is left after pulling in the outer faces.
    """
    if not t:
        return [[v * cell for v in b] for b in cover(cells)]
    cells = set(cells)
    fine = set()
    # index 2n is the seam at n*cell, index 2n+1 the core of cell n
    for c in cells:
        for d in itertools.product((0, 1, 2), repeat=3):
            f = tuple(2 * c[k] + d[k] for k in range(3))
            need = itertools.product(*((c[k] - 1, c[k]) if d[k] == 0 else (c[k],) if d[k] == 1 else (c[k], c[k] + 1) for k in range(3)))
            if all(q in cells for q in need):
                fine.add(f)
    def at(i):
        return (i // 2) * cell + (t if i % 2 else -t)
    return [[at(b[0]), at(b[1]), at(b[2]), at(b[3]), at(b[4]), at(b[5])] for b in cover(fine)]


def block(x0, y0, z0, x1, y1, z1):
    return set(itertools.product(range(x0, x1), range(y0, y1), range(z0, z1)))


# ---------- files ----------

def write(name, fixed, loose, start=None, goal=None, gap=0, source="", note="", **expect):
    parts = []
    for n, c in fixed.items():
        parts.append({"name": n, "fixed": True, "boxes": trimmed(c, gap // 2)})
    for n, c in loose.items():
        parts.append({"name": n, "boxes": trimmed(c, gap // 2)})
    data = {"name": name, "unit": "um", "note": note, "grid": {"cell": CELL, "gap": gap}, "parts": parts,
            "start": {n: [v * CELL for v in (start or {}).get(n, (0, 0, 0))] for n in loose},
            "goal": goal, "expect": {"mode": "slide", "source": source, **expect}}
    got = Grid(data).solve(limit=expect.pop("limit", 400_000))
    data["expect"].pop("limit", None)
    got.pop("seconds")
    data["expect"]["grid"] = got
    for k in ("solvable", "placements"):
        if k in data["expect"] and k in got and data["expect"][k] != got[k]:
            raise AssertionError((name, k, data["expect"][k], got[k]))
    if "solvable" in got:
        data["expect"].setdefault("solvable", got["solvable"])
    dump(data, HERE / (name + ".json"))
    print(name, got)


def at(**goal):
    """Goal: these parts at these whole places."""
    return {"in": {n: [[v * CELL - CELL // 4 for v in p], [v * CELL + CELL // 4 for v in p]] for n, p in goal.items()}}


def tray(w, h, thick=1):
    """Closed flat tray, one cell deep, with floor and lid."""
    body = block(-1, -1, -1, w + 1, h + 1, 2)
    return body - block(0, 0, 0, w, h, 1)


def bolts():
    # T-slot open at +x: head 3 wide in a wide layer, shank 1 wide in a narrow slot
    base = block(0, -2, 0, 5, 3, 4)
    slot = block(1, -1, 1, 5, 2, 2) | block(1, 0, 2, 5, 1, 4)
    bolt = block(1, -1, 1, 2, 2, 2) | block(1, 0, 2, 2, 1, 6)
    write("bolt_slot", {"Block": base - slot}, {"Bolt": bolt}, goal={"out": ["Bolt"]},
          note="A T-bolt in a slot that is open at one end. It can only leave through that end.",
          source="by hand: four places in the slot, then free", solvable=True)
    closed = block(1, -1, 1, 4, 2, 2) | block(1, 0, 2, 4, 1, 4)
    write("bolt_slot_closed", {"Block": base - closed}, {"Bolt": bolt}, goal={"out": ["Bolt"]},
          note="The same slot with both ends closed. The bolt has three places and never leaves.",
          source="by hand", solvable=False, placements=3)
    hole = closed | block(3, -1, 2, 4, 2, 4)
    write("bolt_keyhole", {"Block": base - hole}, {"Bolt": bolt}, goal={"out": ["Bolt"]},
          note="A keyhole. The head fits through the wide end of the slot only.",
          source="by hand", solvable=True)


def hooks():
    ring = {(x, y, 0) for x in range(3) for y in range(3)} - {(1, 1, 0), (2, 2, 0)}
    write("hook", {"Tray": tray(5, 4)}, {"Ring": ring, "Peg": {(1, 1, 0)}}, goal=at(Ring=(2, 1, 0), Peg=(2, 1, 0)),
          note="Two hooked parts of GridMotion.lean (`hook`) in a closed tray. Neither can move alone.",
          source="proofs/GridMotion.lean, hook_together: both parts always move together, so 3 by 2 places",
          solvable=True, placements=6)
    write("hook_gap", {"Tray": tray(5, 4)}, {"Ring": ring, "Peg": {(1, 1, 0)}}, goal=at(Ring=(2, 1, 0), Peg=(2, 1, 0)), gap=400,
          note="The same with a gap of 0.4 mm between neighbouring cells. The peg still cannot leave the ring.",
          source="proofs/GridMotion.lean, hook_together with printed_iff_whole", solvable=True, placements=6)


def tiles(w, h, gap=0):
    names = [str(i + 1) for i in range(w * h - 1)]
    start = {n: (i % w, h - 1 - i // w, 0) for i, n in enumerate(names)}
    return names, start


def sliding():
    for w, h, count, far, src in ((2, 2, 12, 6, "by hand: three tiles go round, 12 places in one ring"),
                                  (3, 2, 360, 21, "half of 6! places; 21 moves at most, https://oeis.org/A151944")):
        names, start = tiles(w, h)
        for gap in (0, 400):
            # goal: an arrangement at the largest distance, found below
            goal = farthest(w, h)
            write(f"tiles_{w}x{h}" + ("_gap" if gap else ""), {"Tray": tray(w, h)}, {n: {(0, 0, 0)} for n in names},
                  start=start, goal=at(**goal), gap=gap, note="Sliding tiles in a closed tray, the goal is as far away as possible.",
                  source=src, solvable=True, placements=count, single_cell_moves=far)
    names, start = tiles(2, 2)
    swap = dict(start); swap["1"], swap["2"] = start["2"], start["1"]
    write("tiles_2x2_odd", {"Tray": tray(2, 2)}, {n: {(0, 0, 0)} for n in names}, start=start, goal=at(**swap), gap=400,
          note="Two tiles swapped. Parity forbids it.", source="parity of the permutation", solvable=False, placements=12)


def farthest(w, h):
    names, start = tiles(w, h)
    first = tuple(start[n][:2] for n in names)
    dist, todo = {first: 0}, [first]
    for s in todo:
        taken = set(s)
        for i, (x, y) in enumerate(s):
            for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                q = (x + a, y + b)
                if 0 <= q[0] < w and 0 <= q[1] < h and q not in taken:
                    r = s[:i] + (q,) + s[i + 1:]
                    if r not in dist:
                        dist[r] = dist[s] + 1
                        todo.append(r)
    last = todo[-1]
    print("  farthest", dist[last], "of", len(dist))
    return {n: (*last[i], 0) for i, n in enumerate(names)}


def flat(rows):
    """Rows from top to bottom to cells, y up."""
    out = {}
    for y, row in enumerate(reversed(rows)):
        for x, c in enumerate(row):
            if c not in ".":
                out.setdefault(c, set()).add((x, y, 0))
    return out


def moved_to(parts, rows):
    end, goal = flat(rows), {}
    for n in parts:
        a, b = min(parts[n]), min(end[n])
        d = tuple(v - u for u, v in zip(a, b))
        assert {tuple(u + v for u, v in zip(c, d)) for c in parts[n]} == end[n]
        goal[n] = d
    return goal


def ferry():
    a = ["OO..A", "OO..A", "LLT.A", "LDTTB", "LDTBB"]
    b = ["DLLOO", "DLTOO", ".LTTA", "..TBA", "..BBA"]
    parts = flat(a)
    goal = at(**moved_to(parts, b))
    for gap in (0, 400):
        write("ferry" + ("_gap" if gap else ""), {"Tray": tray(5, 5)}, parts, goal=goal, gap=gap,
              note="Six pieces of the puzzle Ferry after the key is lifted out.",
              source="research/puzzles/ferry.md: 61 layouts in this component, 16 single cell slides, 12 group steps, 7 group glides",
              solvable=True, placements=61, single_cell_moves=16)


def klotski():
    # found by a random search over small sets of blocks: 334 places, and the big
    # block needs 48 single cell slides to reach the upper right corner
    blocks = [(2, 2), (2, 1), (1, 1), (1, 2), (2, 1), (1, 2), (1, 1)]
    places = [(0, 1), (0, 0), (1, 3), (3, 1), (2, 0), (2, 1), (0, 3)]
    names = ["K", "A", "B", "C", "D", "E", "F"]
    parts = {n: block(x, y, 0, x + w, y + h, 1) for n, (w, h), (x, y) in zip(names, blocks, places)}
    goal = at(K=(2, 1, 0))
    for gap in (0, 400):
        write("klotski_small" + ("_gap" if gap else ""), {"Tray": tray(4, 4)}, parts, goal=goal, gap=gap,
              note="Bring the two by two block K to the upper right corner. All parts are blocks.",
              source="a separate search over block corners: 334 places, 48 single cell slides", solvable=True, placements=334, single_cell_moves=48)


def false_twin():
    piece = [(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, 2, 0), (0, 0, 1), (1, 2, 1), (1, 3, 1), (2, 3, 1)]
    packs = {"A": [lambda x, y, z: (x, y, z), lambda x, y, z: (x, 3 - y, 1 - z), lambda x, y, z: (3 - x, y, 1 - z), lambda x, y, z: (3 - x, 3 - y, z)],
             "B": [lambda x, y, z: (x, y, z), lambda x, y, z: (3 - y, x, z), lambda x, y, z: (3 - x, 3 - y, z), lambda x, y, z: (y, 3 - x, z)]}
    for k, maps in packs.items():
        solids = [{f(*c) for c in piece} for f in maps]
        assert set().union(*solids) == block(0, 0, 0, 4, 4, 2)
        write("false_twin_" + k.lower(), {"P0": solids[0]}, {f"P{i}": solids[i] for i in (1, 2, 3)}, goal={"out": ["P1", "P2", "P3"]},
              note="Four equal pieces fill 4 by 4 by 2. " + ("Two pairs pull apart." if k == "A" else "No piece and no group can move at all."),
              source="research/puzzles/false_twin.md: " + ("pairs {0,1} and {2,3} part along x" if k == "A" else "translational lock, and isolated with turns"),
              solvable=k == "A", **({"placements": 1} if k == "B" else {}))


def universal():
    u = module("check_universal_box")
    for name, n, R in (("universal_box_1", 1, {(0,), (1,)}), ("universal_box_1_stuck", 1, {(0,)}), ("universal_box_2_path", 2, {(0, 0), (0, 1), (1, 1)})):
        pos, D, good = u.tables(n, R)
        V = len(D)
        room = u.cavity(n, V)
        wall = u.solid_box(room)
        legal = u.machine(n, R)
        x0 = min(R)
        x, o, p = min(a for a in legal if a[0] == x0)
        plates = {f"Plate {i}": u.plate(n, V, D, i) for i in range(n)}
        x1 = max(R) if len(R) > 1 else (1,)
        write(name, {"Box": wall}, {**plates, "Comb": u.comb(n, V), "Key": u.key(n, V, good)},
              start={**{f"Plate {i}": (x[i], 0, 0) for i in range(n)}, "Comb": o, "Key": p},
              goal=at(**{f"Plate {i}": (x1[i], 0, 0) for i in range(n)}),
              note=f"One box for every puzzle. {n} plates, allowed positions {sorted(R)}.",
              source=f"proofs/UniversalBox.lean, same_puzzle. lab/check_universal_box.py counts {len(legal)} arrangements",
              solvable=x1 in R, placements=len(legal) if len(R) > 1 or n == 1 else None, positions=len(R))


def plates_on_rods(name, N, rules, s, goal, source):
    """The box of proofs/PlatesOnRods.lean. A rule is a list of (piece, wanted position)."""
    M = len(rules)
    sharp = [not any((i, not b) in c for i, b in c) for c in rules]
    choice = lambda r, k: (rules[r] * 3)[k][0]
    stop = lambda r, k, i: choice(r, k) == i
    named = lambda r, i: any(stop(r, k, i) for k in range(3))
    window = lambda x, z: 0 <= x < 8 * M and 2 <= x % 8 <= 3 and 0 <= z <= 1
    def hollow(x, y, z):
        return ((0 <= y < 3 * N and y % 3 and -1 - y // 3 <= x <= 8 * M and -1 <= z <= 3 + N - y // 3)
                or (0 <= y <= 3 * N and y % 3 == 0 and window(x, z))
                or (y in (-1, 3 * N + 1) and 0 <= x < 8 * M and 2 <= x % 8 <= 5 and 0 <= z <= 1)
                or (y <= -2 and -1 - x // 8 <= y and window(x, z))
                or (3 * N + 2 <= y <= 3 * N + M - x // 8 and window(x, z)))
    low, high = (-1 - N, -1 - M, -2), (8 * M + 1, 3 * N + M + 1, N + 4)
    outer = block(*(v - 1 for v in low), *(v + 2 for v in high))
    room = {c for c in outer if hollow(*c)}
    def rod(r):
        out = {(8 * r + 2, y, 0) for y in range(-1 - r, 3 * N + M - r + 1)}
        out |= {(8 * r + a, y, 0) for a in (3, 4) for y in (-1, 3 * N + 1)}
        if sharp[r]:
            for i, b in rules[r]:
                out |= {(8 * r + a, 3 * i + (1 if b else 2), 0) for a in (0, 1, 3, 4)}
        return out
    def plate(i):
        out = set()
        for x in range(-1 - i, 8 * M + 1):
            for z in range(-1, 3 + N - i + 1):
                m, r = x % 8, x // 8
                if (x < 0 or x == 8 * M or z == -1 or z >= 2 or m >= 6 or ((m <= 1 or m >= 4) and not named(r, i))
                        or (m == 0 and z == 0 and stop(r, 0, i)) or (m == 5 and z == 0 and stop(r, 1, i))
                        or (m in (0, 5) and z == 1 and stop(r, 2, i))):
                    out.add((x, 3 * i + 1, z))
        return out
    # a legal start: rod r stands at a choice that is met
    def rod_place(r, x):
        for p, q in ((0, 0), (1, 0), (0, 1)):
            k = 2 if q else 1 if p else 0
            i, b = (rules[r] * 3)[k]
            if x[i] == b:
                return (p, 0, q)
        raise ValueError("the start breaks a rule")
    loose = {f"Plate {i}": plate(i) for i in range(N)} | {f"Rod {r}": rod(r) for r in range(M)}
    allowed = [x for x in itertools.product((False, True), repeat=N) if all(any(x[i] == b for i, b in c) for c in rules)]
    write(name, {"Box": outer - room}, loose,
          start={f"Plate {i}": (0, int(s[i]), 0) for i in range(N)} | {f"Rod {r}": rod_place(r, s) for r in range(M)},
          goal=at(**{f"Plate {i}": (0, int(goal[i]), 0) for i in range(N)}),
          note=f"Plates and rods. Rules {rules}. Allowed positions {[''.join(str(int(v)) for v in x) for x in allowed]}.",
          source=source, solvable=reach(allowed, s, goal), positions=len(allowed))


def reach(allowed, s, t):
    seen, todo = {s}, [s]
    for x in todo:
        for y in allowed:
            if y not in seen and sum(a != b for a, b in zip(x, y)) == 1:
                seen.add(y)
                todo.append(y)
    return t in seen


def rods():
    src = "proofs/PlatesOnRods.lean, rules_box: shows exactly the allowed positions, each visible slide is one move"
    T, F = True, False
    plates_on_rods("plates_rods_1", 2, [[(0, T), (1, T)]], (T, F), (F, T), src)
    # exactly one of two is on: two rules, two positions that are not neighbours
    plates_on_rods("plates_rods_2_apart", 2, [[(0, T), (1, T)], [(0, F), (1, F)]], (T, F), (F, T), src)
    plates_on_rods("plates_rods_3", 3, [[(0, T), (1, T), (2, T)]], (T, F, F), (F, F, T), src)


def punched():
    u = module("check_punched_card")
    for name, m, rules, on in (("punched_card_1", (2,), [(0, 0, [{0, 1}])], [True]),
                               ("punched_card_1_blank", (2,), [(0, 0, [{0, 1}])], [False]),
                               ("punched_card_2", (2, 2), [(0, 0, [{0, 1}, {1}]), (1, 0, [{0}, {0, 1}])], [True, True])):
        count = u.check(m, rules, on)
        parts, room, walls = u.tray(m, rules, on)
        n = len(m)
        options = [u.places(p, room) for p in parts]
        # start: all sliders at zero. Goal: all at the last place
        def find(k, used, chosen):
            if k == len(parts):
                return chosen
            for t, c in sorted(options[k], key=lambda q: q[0]):
                if not c & used and (k >= n or t[1] == 0):
                    got = find(k + 1, used | c, chosen + [t])
                    if got:
                        return got
        t = find(0, frozenset(), [])
        names = [f"Slider {i}" for i in range(n)] + ["Bar", "Card"]
        lo = [min(c[k] for c in room) - 1 for k in range(3)]
        hi = [max(c[k] for c in room) + 2 for k in range(3)]
        walls = block(*lo, *hi) - room
        goal = {f"Slider {i}": (t[i][0], 2 * (m[i] - 1), t[i][2]) for i in range(n)}
        write(name, {"Tray": walls}, dict(zip(names, parts)), start=dict(zip(names, t)), goal=at(**goal),
              note=f"Punched card tray with the bar kept level. Slider places {m}, rules {[(w, l, [sorted(a) for a in s]) for w, l, s in rules]}, punched {on}.",
              source=f"lab/check_punched_card.py: {count} arrangements in all, positions and moves as the punched rules say")


JOBS = [bolts, hooks, sliding, ferry, klotski, false_twin, universal, rods, punched]

if __name__ == "__main__":
    want = sys.argv[1:]
    for job in JOBS:
        if not want or any(w in job.__name__ for w in want):
            job()
