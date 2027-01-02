"""Reference solver for puzzles whose parts are made of equal cubes.

The program reads a parts file, turns every part into unit cells, and searches
all whole arrangements. A step slides one group of parts by one cell along one
axis. Parts never turn. By proofs/GridMotion.lean (`glide_iff_whole` and
`printed_iff_whole`) these steps reach the same whole arrangements as every
continuous sliding motion, also with several parts at once. So the answer is
exact for sliding, and every other solver can be compared with it.

It shares no code with the other solvers in this folder.

    python3 grid_check.py examples/hook.json            one file, printed
    python3 grid_check.py examples/*.json --check       compare with `expect`
    python3 grid_check.py examples/hook.json --write    store the answer in `expect.grid`

The cell size comes from `grid.cell` in the file. A part may be a little
smaller than its cells. Then the program tests that it lies inside its full
cells and contains its trimmed cells, and says whether the theorem applies.

Words. An arrangement is APART when a flat cut across one axis separates the
parts into two groups. From there one group can leave for good. Apart
arrangements are not expanded, so `placements` counts the whole arrangements
that hang together and can be reached. Use `limit` for large puzzles.
"""
from __future__ import annotations

import argparse
import itertools
import json
import subprocess
import sys
import time
from collections import deque


def load(path):
    with open(path) as f:
        return json.load(f)


def piece_boxes(part):
    """Boxes of a part. Pieces given by corners must be boxes too."""
    out = [tuple(b) for b in part.get("boxes", [])]
    for corners in part.get("pieces", []):
        lo = [min(c[k] for c in corners) for k in range(3)]
        hi = [max(c[k] for c in corners) for k in range(3)]
        if len({tuple(c) for c in corners}) != 8 or any(c[k] not in (lo[k], hi[k]) for c in corners for k in range(3)):
            raise ValueError(f"{part['name']} has a piece that is not a box")
        out.append((*lo, *hi))
    return out


def covered(box, boxes):
    """True if the box lies in the union of the boxes. Exact, by cutting."""
    x0, y0, z0, x1, y1, z1 = box
    if x0 >= x1 or y0 >= y1 or z0 >= z1:
        return True
    for a0, b0, c0, a1, b1, c1 in boxes:
        if max(x0, a0) < min(x1, a1) and max(y0, b0) < min(y1, b1) and max(z0, c0) < min(z1, c1):
            rest = []
            if x0 < a0: rest.append((x0, y0, z0, a0, y1, z1)); x0 = a0
            if a1 < x1: rest.append((a1, y0, z0, x1, y1, z1)); x1 = a1
            if y0 < b0: rest.append((x0, y0, z0, x1, b0, z1)); y0 = b0
            if b1 < y1: rest.append((x0, b1, z0, x1, y1, z1)); y1 = b1
            if z0 < c0: rest.append((x0, y0, z0, x1, y1, c0))
            if c1 < z1: rest.append((x0, y0, c1, x1, y1, z1))
            return all(covered(r, boxes) for r in rest)
    return False


def cells_of(part, cell):
    """Unit cells whose centre lies in the part, and the largest trim at any face."""
    boxes = piece_boxes(part)
    cells = set()
    for b in boxes:
        ranges = []
        for k in range(3):
            # cell n has its centre at n*cell + cell/2
            lo = -((-(2 * b[k] - cell)) // (2 * cell))
            hi = (2 * b[k + 3] - cell) // (2 * cell)
            ranges.append(range(lo, hi + 1))
        cells.update(itertools.product(*ranges))
    full = [(x * cell, y * cell, z * cell, (x + 1) * cell, (y + 1) * cell, (z + 1) * cell) for x, y, z in cells]
    for b in boxes:
        if not covered(b, full):
            raise ValueError(f"{part['name']} sticks out of its cells")
    marks = sorted({min(v % cell, -v % cell) for b in boxes for v in b})
    trim = next((t for t in marks if all(
        covered((x * cell + t, y * cell + t, z * cell + t, (x + 1) * cell - t, (y + 1) * cell - t, (z + 1) * cell - t), boxes)
        for x, y, z in cells)), None)
    if trim is None:
        raise ValueError(f"{part['name']} does not contain its trimmed cells")
    return cells, trim


class Grid:
    def __init__(self, data, cell=None):
        self.data = data
        self.cell = cell = cell or data.get("grid", {}).get("cell", 10000)
        # fixed parts become one body with number 0
        self.names, self.cells, self.gap, trims = ["(fixed)"], [set()], 0, []
        start = data.get("start", {})
        where = [(0, 0, 0)]
        for p in data["parts"]:
            c, t = cells_of(p, cell)
            trims.append((t, p.get("fixed", False)))
            if p.get("fixed"):
                self.cells[0] |= c
            else:
                s = start.get(p["name"], [0, 0, 0])
                s = s["shift"] if isinstance(s, dict) else s
                near = [round(v / cell) for v in s]
                self.names.append(p["name"])
                self.cells.append(c)
                where.append(tuple(near))
        self.anchored = bool(self.cells[0])
        if not self.anchored:                      # nothing fixed: hold the first part
            del self.names[0], self.cells[0], where[0]
        self.start = tuple(where)
        self.n = len(self.cells)
        loose = [t for t, f in trims if not f]
        self.trim = (max(loose, default=0), max((t for t, f in trims if f), default=0))
        r = max(2 * self.trim[0], self.trim[0] + self.trim[1])
        moving = self.n - 1
        self.theorem = (moving + 1) * r < cell
        self.hit = {}
        for i, j in itertools.combinations(range(self.n), 2):
            self.hit[i, j] = {(a[0] - b[0], a[1] - b[1], a[2] - b[2]) for a in self.cells[i] for b in self.cells[j]}
        self.box = [[(min(c[k] for c in s), max(c[k] for c in s) + 1) for k in range(3)] for s in self.cells]

    def overlap(self, i, j, t):
        if i > j:
            i, j = j, i
        return (t[j][0] - t[i][0], t[j][1] - t[i][1], t[j][2] - t[i][2]) in self.hit[i, j]

    def legal(self, t):
        return not any(self.overlap(i, j, t) for i, j in self.hit)

    def apart(self, t):
        for k in range(3):
            spans = sorted((self.box[i][k][0] + t[i][k], self.box[i][k][1] + t[i][k]) for i in range(self.n))
            end = spans[0][1]
            for lo, hi in spans[1:]:
                if lo >= end:
                    return True
                end = max(end, hi)
        return False

    def groups(self, t, k, e):
        """Smallest groups that can take one step: each part with everything it pushes."""
        found = set()
        pushes = []
        for i in range(self.n):
            s = list(t)
            s[i] = tuple(v + (e if a == k else 0) for a, v in enumerate(t[i]))
            pushes.append([j for j in range(self.n) if j != i and self.overlap(i, j, s)])
        for i in range(1, self.n):
            group, todo = {i}, [i]
            while todo:
                for j in pushes[todo.pop()]:
                    if j not in group:
                        group.add(j)
                        todo.append(j)
            if 0 not in group:
                found.add(frozenset(group))
        return found

    def neighbours(self, t):
        for k in range(3):
            for e in (1, -1):
                for g in self.groups(t, k, e):
                    yield g, (k, e), tuple(tuple(v + (e if a == k and i in g else 0) for a, v in enumerate(p)) for i, p in enumerate(t))

    def glides(self, t):
        """One move: any group slides any whole distance along one axis.

        Used only for the length of a solution. All groups that can move together
        are unions of smallest groups.
        """
        seen = set()
        for k in range(3):
            for e in (1, -1):
                small = list(self.groups(t, k, e))
                unions = {frozenset()}
                for g in small:
                    unions |= {u | g for u in unions}
                unions.discard(frozenset())
                for u in unions:
                    s = t
                    while True:
                        s = tuple(tuple(v + (e if a == k and i in u else 0) for a, v in enumerate(p)) for i, p in enumerate(s))
                        if not self.legal(s):
                            break
                        if s not in seen:
                            seen.add(s)
                            yield u, (k, e), s
                        if self.apart(s):
                            break

    def at_goal(self, t):
        goal = self.data.get("goal")
        if not goal:
            return False
        where = dict(zip(self.names, t))
        if "in" in goal:
            shift = {p["name"]: p for p in self.data["parts"]}
            for name, (lo, hi) in goal["in"].items():
                if name not in shift:
                    raise ValueError("goal names an unknown part " + name)
                for k in range(3):
                    v = where[name][k] * self.cell
                    if lo is not None and lo[k] is not None and v < lo[k]: return False
                    if hi is not None and hi[k] is not None and v > hi[k]: return False
            return True
        return False                              # `out` goals are answered by `frees`

    def split(self, t, present):
        """Cut the present parts by flat cuts until no cut separates a group."""
        groups, k, still = [sorted(present)], 0, 0
        while still < 3:
            new = []
            for g in groups:
                spans = sorted((self.box[i][k][0] + t[i][k], self.box[i][k][1] + t[i][k], i) for i in g)
                now, end = [spans[0][2]], spans[0][1]
                for lo, hi, i in spans[1:]:
                    if lo >= end:
                        new.append(sorted(now))
                        now = []
                    now.append(i)
                    end = max(end, hi)
                new.append(sorted(now))
            still = still + 1 if len(new) == len(groups) else 1
            groups, k = new, (k + 1) % 3
        return groups

    def frees(self, key, first, limit):
        """Can part `key` go infinitely far from all others? Exact for whole steps.

        Once a flat cut separates two groups, each group can go away for good, and
        a group that is gone never blocks. So after a cut only the group with the
        key matters. `first` is the list of cut arrangements reached with all parts.
        """
        seen, queue = set(), deque()
        def add(t, present):
            for g in self.split(t, present):
                if key in g:
                    if len(g) == 1:
                        return True
                    o = t[g[0]]
                    s = (tuple(g), tuple(tuple(v - w for v, w in zip(t[i], o)) for i in g))
                    if s not in seen:
                        seen.add(s)
                        queue.append(s)
            return False
        for t in first:
            if add(t, range(self.n)):
                return True
        while queue:
            g, places = queue.popleft()
            t = dict(zip(g, places))
            for k in range(3):
                for e in (1, -1):
                    pushes = {}
                    for i in g:
                        s = dict(t)
                        s[i] = tuple(v + (e if a == k else 0) for a, v in enumerate(t[i]))
                        pushes[i] = [j for j in g if j != i and self.overlap(i, j, s)]
                    for i in g:
                        group, todo = {i}, [i]
                        while todo:
                            for j in pushes[todo.pop()]:
                                if j not in group:
                                    group.add(j)
                                    todo.append(j)
                        if len(group) < len(g):
                            s = {j: tuple(v + (e if a == k and j in group else 0) for a, v in enumerate(t[j])) for j in g}
                            if add(s, g):
                                return True
            if len(seen) > limit:
                return None
        return False

    def solve(self, limit=2_000_000, moves=True, keep=False):
        began = time.time()
        if not self.legal(self.start):
            raise ValueError("the parts overlap at the start")
        out = (self.data.get("goal") or {}).get("out")
        back = {self.start: None}
        queue, links, goals, free, full = deque([self.start]), 0, [], [], True
        if self.at_goal(self.start):
            goals.append(self.start)
        while queue:
            t = queue.popleft()
            if self.apart(t):
                free.append(t)
                continue
            for g, d, s in self.neighbours(t):
                links += 1
                if s not in back:
                    back[s] = (t, g, d)
                    queue.append(s)
                    if self.at_goal(s):
                        goals.append(s)
            if len(back) > limit:
                full = False
                break
        known = len(back) - len(free)
        answer = {"cell": self.cell, "placements": known, "single_group_links": links,
                  "complete": full, "falls_apart": bool(free), "theorem_applies": self.theorem}
        if self.data.get("goal"):
            if out:
                each = [self.frees(self.names.index(n), free, limit) for n in out]
                answer["solvable"] = None if not full and not all(each) else None if None in each else all(each)
            else:
                answer["solvable"] = bool(goals) if full or goals else None
            if goals:
                answer["unit_steps"] = self.length(back, goals[0])
        if not full:
            answer = self.partial(answer)
        answer["seconds"] = round(time.time() - began, 3)
        if moves and full and (goals or free):
            # the number of moves to the goal, and the level: moves until something comes off
            targets = []
            if goals: targets.append(("moves", self.at_goal))
            if free: targets.append(("level", self.apart))
            answer.update(self.levels(targets, limit))
        if keep:
            self.back, self.goals, self.free = back, goals, free
        return answer

    @staticmethod
    def partial(answer):
        """Counts of a search that hit its limit say nothing, so give them other names."""
        names = {"placements": "placements_seen", "single_group_links": "links_seen"}
        return {names.get(k, k): v for k, v in answer.items()}

    @staticmethod
    def length(back, t):
        n = 0
        while back[t]:
            t = back[t][0]
            n += 1
        return n

    def levels(self, targets, limit):
        found, left = {}, dict(targets)
        depth, queue = {self.start: 0}, deque([self.start])
        for name, test in targets:
            if test(self.start):
                found[name] = 0
                left.pop(name)
        while queue and left:
            t = queue.popleft()
            if self.apart(t):
                continue
            for _, _, s in self.glides(t):
                if s in depth:
                    continue
                depth[s] = depth[t] + 1
                queue.append(s)
                for name in [n for n, test in left.items() if test(s)]:
                    found[name] = depth[s]
                    left.pop(name)
            if len(depth) > limit:
                break
        return found

    def fast(self, core, limit=20_000_000, mode=3):
        """The same answer from the C++ core, for large puzzles."""
        text = [str(self.n)]
        for c in self.cells:
            text.append(str(len(c)) + " " + " ".join(f"{x} {y} {z}" for x, y, z in sorted(c)))
        text.append(" ".join(str(v) for t in self.start for v in t))
        goal = self.data.get("goal") or {}
        text.append(f"{limit} {mode} {int('in' in goal)}")
        if "in" in goal:
            big = 10 ** 6
            row = []
            for name in self.names:
                lo, hi = goal["in"].get(name, (None, None))
                for k in range(3):
                    a = lo[k] if lo is not None and lo[k] is not None else None
                    b = hi[k] if hi is not None and hi[k] is not None else None
                    row += [-big if a is None else -(-a // self.cell), big if b is None else b // self.cell]
            text.append(" ".join(map(str, row)))
        began = time.time()
        raw = json.loads(subprocess.run([core], input="\n".join(text), capture_output=True, text=True, check=True).stdout)
        raw = {k: v for k, v in raw.items() if v != -1 and k != "glide_places"}
        answer = {"cell": self.cell, **raw, "theorem_applies": self.theorem, "seconds": round(time.time() - began, 3)}
        if not raw["complete"]:
            answer = self.partial(answer)
        if "in" in goal:
            answer["solvable"] = "unit_steps" in raw or "moves" in raw or (False if raw["complete"] else None)
        return answer

    def legal_count(self, limit=200_000_000):
        """All legal whole arrangements inside the fixed body, reached or not."""
        if not self.anchored:
            return None
        lo = [self.box[0][k][0] for k in range(3)]
        hi = [self.box[0][k][1] for k in range(3)]
        places = []
        for i in range(1, self.n):
            b = self.box[i]
            places.append([p for p in itertools.product(*(range(lo[k] - b[k][0], hi[k] - b[k][1] + 1) for k in range(3)))
                           if p not in self.hit[0, i]])
        total = 0
        def fill(i, t):
            nonlocal total
            if i == self.n:
                total += 1
                return
            for p in places[i - 1]:
                s = t + [p]
                if not any((p[0] - t[j][0], p[1] - t[j][1], p[2] - t[j][2]) in self.hit[j, i] for j in range(1, i)):
                    fill(i + 1, s)
        fill(1, [(0, 0, 0)])
        return total


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="+")
    ap.add_argument("--cell", type=int)
    ap.add_argument("--limit", type=int, default=2_000_000)
    ap.add_argument("--check", action="store_true", help="compare with expect.grid")
    ap.add_argument("--write", action="store_true", help="store the answer in expect.grid")
    ap.add_argument("--no-moves", action="store_true")
    ap.add_argument("--core", help="path of the compiled grid_check.cpp, for large puzzles")
    a = ap.parse_args()
    bad = 0
    for path in a.files:
        data = load(path)
        if "grid" not in data and not a.cell:
            print(f"{path}: no grid, skipped")
            continue
        grid = Grid(data, a.cell)
        got = grid.fast(a.core, a.limit, 1 if a.no_moves else 3) if a.core else grid.solve(a.limit, not a.no_moves)
        want = data.get("expect", {}).get("grid")
        if a.check and want:
            keys = [k for k in want if k in got and k != "seconds" and not k.endswith("_seen")]
            wrong = {k: (want[k], got[k]) for k in keys if want[k] != got[k]}
            print(f"{path}: {'agrees' if not wrong else 'DIFFERS ' + str(wrong)}")
            bad += bool(wrong)
        else:
            print(path, json.dumps(got))
        if a.write:
            got.pop("seconds")
            data.setdefault("expect", {})["grid"] = got
            dump(data, path)
    sys.exit(bad)


def dump(data, path):
    """Write JSON with one piece per line."""
    text = json.dumps(data, indent=1)
    import re
    text = re.sub(r"\[\s+((?:-?\d+|null)(?:,\s+(?:-?\d+|null))*)\s+\]", lambda m: "[" + re.sub(r"\s+", "", m[1]) + "]", text)
    with open(path, "w") as f:
        f.write(text + "\n")


if __name__ == "__main__":
    main()
