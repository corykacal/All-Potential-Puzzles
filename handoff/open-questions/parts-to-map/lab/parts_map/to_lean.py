"""Turn a puzzle made of axis-parallel boxes into a Lean file that proves what it can do.

    python3 -B lab/parts_map/to_lean.py PARTS.json -o Puzzle.lean
    python3 -B lab/parts_map/to_lean.py PARTS.json --certificate FILE -o Puzzle.lean

The Lean file imports proofs/BoxPuzzleCheck.lean. It holds the boxes, the start, the goal and a
certificate. Its theorems are about continuous sliding of all parts at once. The kernel of Lean runs the
check, so nothing in this program has to be trusted.

Without `--certificate` a small search in this file finds all rooms that can be reached and the theorem
describes the whole map. It is meant for small puzzles. With `--certificate` the rooms and trees come from
the box engine, see CERTIFICATE.md. Sizes are whole numbers in the unit of the parts file.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
import time

import numpy as np

NO = -(1 << 50)          # stands for "nothing known"
AX = "XYZ"


# ---------- the puzzle ----------

class Puzzle:
    """Part 0 is fixed, all others are loose. All fixed parts of the file are joined into part 0."""

    def __init__(self, data, also=()):
        fixed = [p for p in data["parts"] if p.get("fixed")]
        loose = [p for p in data["parts"] if not p.get("fixed")]
        for p in data["parts"]:
            if "boxes" not in p:
                raise SystemExit(f"part {p['name']} is not made of boxes")
        self.title = data["name"]
        self.note = data.get("note", "")
        self.unit = data.get("unit", "um")
        start = data.get("start", {})
        st = lambda p: start.get(p["name"], [0, 0, 0])
        base = [[b[k] + st(p)[k % 3] for k in range(6)] for p in fixed for b in p["boxes"]]
        self.names = [" and ".join(p["name"] for p in fixed) or "nothing"] + [p["name"] for p in loose]
        self.boxes = [base] + [p["boxes"] for p in loose]
        for bs in self.boxes:
            for b in bs:
                if not all(b[k] < b[k + 3] for k in range(3)):
                    raise SystemExit(f"flat box {b}")
        self.start = [[0, 0, 0]] + [list(st(p)) for p in loose]
        self.n = len(self.names)
        self.also = [list(ls) for ls in also]
        self.goal = self.read_goal(data.get("goal"))
        self.out = [self.names.index(g) for g in (data.get("goal") or {}).get("out", [])]
        # demands: six links (i, j, axis, gap) for every two boxes, without those that follow from others
        rows = []
        for i in range(self.n):
            for j in range(i + 1, self.n):
                seen = []
                for bi, b in enumerate(self.boxes[i]):
                    for ci, c in enumerate(self.boxes[j]):
                        g = []
                        for k in range(3):
                            g += [b[k + 3] - c[k], c[k + 3] - b[k]]
                        seen.append((g, bi, ci))
                A = np.array([s[0] for s in seen])
                for a, (g, bi, ci) in enumerate(seen):
                    ge = (A >= A[a]).all(1)
                    eq = (A == A[a]).all(1)
                    if (ge & ~eq).any() or eq[:a].any():
                        continue
                    rows.append((i, j, bi, ci, g))
        self.I = np.array([r[0] for r in rows])
        self.J = np.array([r[1] for r in rows])
        self.B = [(r[2], r[3]) for r in rows]
        self.G = np.array([r[4] for r in rows])
        self.d = np.arange(len(rows))

    def read_goal(self, goal):
        out = []
        for name, (lo, hi) in ((goal or {}).get("in") or {}).items():
            g = self.names.index(name)
            for k in range(3):
                if lo[k] is not None:
                    out.append((0, g, k, lo[k]))
                if hi[k] is not None:
                    out.append((g, 0, k, -hi[k]))
        return out

    def link(self, d, s):
        """Link s (0 to 5) of demand d. A link (i, j, k, g) says shift i + g <= shift j on axis k."""
        i, j = int(self.I[d]), int(self.J[d])
        return ((i, j) if s % 2 == 0 else (j, i)) + (s // 2, int(self.G[d, s]))


# ---------- longest chains of links ----------

def closure(n, links):
    """Largest gaps that follow from the links, or None if they contradict each other."""
    L = np.full((3, n, n), NO, dtype=np.int64)
    L[:, range(n), range(n)] = 0
    for i, j, k, g in links:
        if g > L[k, i, j]:
            L[k, i, j] = g
    for m in range(n):
        L = np.maximum(L, clip(L[:, :, m:m + 1] + L[:, m:m + 1, :]))
    if (L[:, range(n), range(n)] > 0).any():
        return None
    return L


def clip(A):
    return np.where(A < NO // 2, NO, A)


def add(L, link):
    """Closure after one more link, or None."""
    i, j, k, g = link
    if L[k, i, j] >= g:
        return L
    if L[k, j, i] + g > 0:
        return None
    M = L.copy()
    M[k] = np.maximum(M[k], clip(L[k][:, i:i + 1] + g + L[k][j:j + 1, :]))
    return M


def path(n, edges, p, q, k, need):
    """Shortest list of references that leads from p to q on axis k with gaps of at least need.
    edges: list of (link, reference)."""
    best = {}
    for (i, j, kk, g), ref in edges:
        if kk == k and g > best.get((i, j), (NO,))[0]:
            best[i, j] = (g, ref)
    layer = {p: (0, [])}
    if p == q and need <= 0:
        return []
    for _ in range(n + 1):
        nxt = {}
        for m, (s, refs) in layer.items():
            for (i, j), (g, ref) in best.items():
                if i == m and s + g > nxt.get(j, (NO,))[0]:
                    nxt[j] = (s + g, refs + [ref])
        if q in nxt and nxt[q][0] >= need:
            return nxt[q][1]
        layer = nxt
    raise AssertionError("no chain")


# ---------- a small search for all rooms ----------

class Search:
    def __init__(self, z, limit=100000, log=None):
        self.z, self.limit, self.log = z, limit, log
        self.rooms = []      # lists of links
        self.L = []          # their closures
        self.trees = []
        self.joins = [None]  # (earlier room, common stop)
        self.ids = 0

    def unmet(self, L):
        """Demands that do not follow from the closure L."""
        z = self.z
        ok = np.zeros(len(z.d), bool)
        for k in range(3):
            ok |= (L[k, z.I, z.J] >= z.G[:, 2 * k]) | (L[k, z.J, z.I] >= z.G[:, 2 * k + 1])
        return ~ok, [ls for ls in z.also if not any(L[k, i, j] >= g for i, j, k, g in ls)]

    def grow(self, seed, W):
        """A room with legal arrangements only whose links all follow from W. It is made large."""
        z, n = self.z, self.z.n
        S = list(seed)
        L = closure(n, S)
        while True:
            bad, rest = self.unmet(L)
            cand = []
            if bad.any():
                for s in range(6):
                    k = s // 2
                    a, b = (z.I, z.J) if s % 2 == 0 else (z.J, z.I)
                    for d in np.nonzero(bad & (W[k, a, b] >= z.G[:, s]))[0]:
                        cand.append(z.link(d, s))
            elif rest:
                cand = [l for ls in rest for l in ls if W[l[2], l[0], l[1]] >= l[3]]
            else:
                break
            best = None
            for l in set(cand):
                M = add(L, l)
                b2, r2 = self.unmet(M)
                slack = W[l[2], l[0], l[1]] - l[3]
                score = (b2.sum() + len(r2), -min(slack, 10 ** 6), l)
                if best is None or score < best[0]:
                    best = (score, l, M)
            S.append(best[1])
            L = best[2]
        for l in sorted(S, key=lambda l: -l[3]):
            T = [x for x in S if x != l]
            M = closure(n, T)
            b2, r2 = self.unmet(M)
            if not b2.any() and not r2:
                S = T
        # no wall that follows from the others
        for l in list(S):
            T = [x for x in S if x != l]
            if closure(n, T)[l[2], l[0], l[1]] >= l[3]:
                S = T
        return S

    def point(self, L):
        """A whole arrangement that satisfies the closure L, with part 0 at home."""
        n = self.z.n
        t = [[0] * 3 for _ in range(n)]
        for k in range(3):
            A = L[k].astype(object)
            done = [0]
            for j in range(1, n):
                lo = [t[i][k] + A[i][j] for i in done if A[i][j] > NO // 2]
                hi = [t[i][k] - A[j][i] for i in done if A[j][i] > NO // 2]
                lo, hi = (max(lo) if lo else None), (min(hi) if hi else None)
                want = self.near[j][k]
                v = want
                if lo is not None and v < lo:
                    v = lo
                if hi is not None and v > hi:
                    v = hi
                t[j][k] = int(v)
                done.append(j)
        return t

    def new_room(self, S, parent, stop):
        self.rooms.append(S)
        self.L.append(closure(self.z.n, S))
        if parent is not None:
            self.joins.append((parent, stop))
        if len(self.rooms) > self.limit:
            raise SystemExit(f"more than {self.limit} rooms")
        return len(self.rooms) - 1

    def run(self):
        z = self.z
        self.near = z.start
        here = []
        for i in range(z.n):
            for j in range(z.n):
                if i != j:
                    here += [(i, j, k, z.start[j][k] - z.start[i][k]) for k in range(3)]
        W = closure(z.n, here)
        bad, rest = self.unmet(W)
        if bad.any() or rest:
            d = np.nonzero(bad)[0]
            raise SystemExit("the start is not legal: " + str([
                (z.names[z.I[x]], z.names[z.J[x]], z.B[x]) for x in d[:3]]) + str(rest[:1]))
        self.new_room(self.grow([], W), None, None)
        r = 0
        while r < len(self.rooms):
            self.trees.append(self.room_tree(r))
            r += 1
            if self.log and r % 20 == 0:
                print(f"  {r} of {len(self.rooms)} rooms", file=sys.stderr, flush=True)
        return self

    def room_tree(self, r):
        walls = self.rooms[r]
        n = self.z.n
        base = [((i, j, k, int(self.L[r][k, i, j])), ("k", (i, j, k))) for k in range(3)
                for i in range(n) for j in range(n) if i != j and self.L[r][k, i, j] > NO // 2]
        self.r = r
        turns, pushed = [], []
        W = closure(n, [])
        for f in walls:
            yes, no = self.fresh(), self.fresh()
            rev = (f[1], f[0], f[2], -f[3])
            T = add(self.L[r], rev)
            W2 = add(W, rev)
            if W[f[2], f[0], f[1]] >= f[3]:
                raise AssertionError
            ctx = pushed + [(rev, ("p", no))]
            tree = self.cross(f, no, base, ctx, [], T, W2)
            turns.append((f, yes, no, tree))
            pushed = pushed + [(f, ("p", yes))]
            W = add(W, f)
        tree = ("enter", r, [("kept", [ref]) for _, ref in pushed])
        for f, yes, no, t in reversed(turns):
            tree = ("turn", f, yes, tree, no, t)
        return tree

    def fresh(self):
        self.ids += 1
        return self.ids

    def enter(self, s, base, ctx, T, W):
        why = []
        n = self.z.n
        for l in self.rooms[s]:
            i, j, k, g = l
            if W[k, i, j] >= g:
                why.append(("kept", path(n, ctx, i, j, k, g)))
            else:
                why.append(("slack", path(n, base + ctx, i, j, k, g + 1)))
        return ("enter", s, why)

    def cross(self, f, no, base, ctx, chosen, T, W):
        """Certificate for one crossing. T and W are closures at the time of passing and on the way out."""
        z, n = self.z, self.z.n
        fi, fj, fk, fg = f
        if T is None:
            for k in range(3):
                for p in range(n):
                    try:
                        return ("cut", p, k, path(n, base + ctx, p, p, k, 1))
                    except AssertionError:
                        pass
            raise AssertionError
        if W[fk, fi, fj] >= fg:
            return ("wall", no, path(n, ctx, fi, fj, fk, fg))
        for s, S in enumerate(self.rooms):
            if all(W[k, i, j] >= g or T[k, i, j] > g for i, j, k, g in S):
                return self.enter(s, base, ctx, T, W)
        # which links are open in every demand
        opened = np.zeros((len(z.d), 6), bool)
        met = np.zeros(len(z.d), bool)
        for s in range(6):
            k = s // 2
            a, b = (z.I, z.J) if s % 2 == 0 else (z.J, z.I)
            g = z.G[:, s]
            o = T[k, b, a] + g <= 0
            if k == fk:
                o &= ~(W[k, fi, a] + g + W[k, b, fj] >= fg)
            opened[:, s] = o
            met |= W[k, a, b] >= g
        count = opened.sum(1)
        count[met & (count > 0)] = 99
        d = int(np.argmin(count)) if len(count) else -1
        extra = None
        for e, ls in enumerate(z.also):
            if any(W[k, i, j] >= g for i, j, k, g in ls):
                continue
            c = sum(1 for l in ls if add(T, l) is not None and add(W, l)[fk, fi, fj] < fg)
            if d < 0 or c < count[d]:
                if extra is None or c < extra[0]:
                    extra = (c, e)
        if extra is None and (d < 0 or count[d] == 99):
            S = self.grow(chosen, W)
            self.new_room(S, self.r, self.point(T))
            return self.enter(len(self.rooms) - 1, base, ctx, T, W)
        if extra:
            links, tag = z.also[extra[1]], ("also", extra[1])
        else:
            links = [z.link(d, s) for s in range(6)]
            tag = ("split", int(z.I[d]), z.B[d][0], int(z.J[d]), z.B[d][1])
        kids = []
        for l in links:
            x = self.fresh()
            T2, W2 = add(T, l), add(W, l)
            if T2 is not None and W2 is None:
                raise AssertionError
            kid = self.cross(f, no, base, ctx + [(l, ("p", x))], chosen + [l], T2, W2)
            if x not in uses(kid) and T2 is not None and W2[fk, fi, fj] < fg:
                return kid
            kids.append((x, kid))
        return ("split", tag, kids)


def uses(t):
    """Numbers of the links of the branch that a tree refers to."""
    kind = t[0]
    if kind == "cut":
        return {r[1] for r in t[3] if r[0] == "p"}
    if kind == "wall":
        return {r[1] for r in t[2] if r[0] == "p"}
    if kind == "enter":
        return {r[1] for _, p in t[2] for r in p if r[0] == "p"}
    if kind == "split":
        return set().union(*[uses(k) for _, k in t[2]]) if t[2] else set()
    if kind == "turn":
        return uses(t[3]) | uses(t[5])
    if kind == "lead":
        return {r[1] for r in t[3] if r[0] == "p"} | uses(t[4])
    raise ValueError(kind)


def knowns(t, out):
    kind = t[0]
    paths = {"cut": lambda: [t[3]], "wall": lambda: [t[2]], "enter": lambda: [p for _, p in t[2]],
             "lead": lambda: [t[3]]}.get(kind, lambda: [])()
    for p in paths:
        for r in p:
            if r[0] == "k" and r[1] not in out:
                out.append(r[1])
    for kid in ([k for _, k in t[2]] if kind == "split" else [t[3], t[5]] if kind == "turn"
                else [t[4]] if kind == "lead" else []):
        knowns(kid, out)
    return out


def size(t):
    kind = t[0]
    kids = ([k for _, k in t[2]] if kind == "split" else [t[3], t[5]] if kind == "turn"
            else [t[4]] if kind == "lead" else [])
    return 1 + sum(size(k) for k in kids)


# ---------- Lean text ----------

def num(v):
    return str(v) if v >= 0 else f"-{-v}"


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def lk(l):
    i, j, k, g = l
    return f"⟨{i}, {j}, .{AX[k]}, {num(g)}⟩"


def stop_text(t):
    return lst("⟨" + ", ".join(num(v) for v in p) + "⟩" for p in t)


class Writer:
    """Writes trees with the references turned into positions in the lists of the checker."""

    def __init__(self, known):
        self.known = {key: p for p, key in enumerate(known)}

    def refs(self, rs, depth, pos):
        return lst(str(depth - 1 - pos[r[1]]) if r[0] == "p" else str(depth + self.known[r[1]])
                   for r in rs)

    def tree(self, t, depth=0, pos=None, fails=()):
        """depth: number of links brought in so far; pos: number of each of them."""
        pos = pos or {}
        kind = t[0]
        if kind == "cut":
            return f"(.cut {t[1]} .{AX[t[2]]} {self.refs(t[3], depth, pos)})"
        if kind == "wall":
            return f"(.wall {fails.index(t[1])} {self.refs(t[2], depth, pos)})"
        if kind == "enter":
            why = lst(f".{w} {self.refs(p, depth, pos)}" for w, p in t[2])
            return f"(.enter {t[1]} {why})"
        if kind == "split":
            out = ".done"
            for x, kid in reversed(t[2]):
                out = f"(.kid {self.tree(kid, depth + 1, {**pos, x: depth}, fails)} {out})"
            tag = t[1]
            return f"(.{tag[0]} {' '.join(map(str, tag[1:]))} {out})"
        if kind == "turn":
            _, f, yes, a, no, b = t
            return (f"(.turn {lk(f)} {self.tree(a, depth + 1, {**pos, yes: depth}, fails)}\n    "
                    f"{self.tree(b, depth + 1, {**pos, no: depth}, (no,) + tuple(fails))})")
        if kind == "lead":
            _, l, x, rs, nxt = t
            return (f"(.lead {lk(l)} {self.refs(rs, depth, pos)} "
                    f"{self.tree(nxt, depth + 1, {**pos, x: depth}, fails)})")
        raise ValueError(kind)


def edges_of(walls):
    return [(l, str(p)) for p, l in enumerate(walls)]


def loop(n, links):
    """A loop with a positive sum: part, axis and positions in the list."""
    best = None
    ed = edges_of(links)
    for k in range(3):
        if closure(n, [l for l in links if l[2] == k]) is not None:
            continue
        for p in range(n):
            try:
                r = path(n, ed, p, p, k, 1)
            except AssertionError:
                continue
            if best is None or len(r) < len(best[2]):
                best = (p, k, r)
    return best


def six_gaps(z, i, j, have):
    """Few of the six gaps between parts i and j that keep all their boxes apart.
    have[s] is the known gap on side s or None. Returns the chosen sides."""
    rows = np.nonzero((z.I == i) & (z.J == j))[0]
    if not len(rows):
        return []
    ok = np.zeros((len(rows), 6), bool)
    for s in range(6):
        if have[s] is not None:
            ok[:, s] = z.G[rows, s] <= have[s]
    left = np.ones(len(rows), bool)
    pick = []
    while left.any():
        gain = ok[left].sum(0)
        s = int(np.argmax(gain))
        if gain[s] == 0:
            raise AssertionError("not legal")
        pick.append(s)
        left &= ~ok[:, s]
    return pick


SIDE = ["xf", "xb", "yf", "yb", "zf", "zb"]


def six_text(vals):
    """vals: six entries None or (gap, path text)."""
    return "⟨" + ", ".join("none" if v is None else f"some ({num(v[0])}, {v[1]})" for v in vals) + "⟩"


def gaps_text(z, known_gap, path_text):
    rows = []
    for i in range(z.n):
        row = []
        for j in range(i + 1, z.n):
            ends = [((i, j) if s % 2 == 0 else (j, i)) + (s // 2,) for s in range(6)]
            have = [known_gap(*e) for e in ends]
            pick = six_gaps(z, i, j, have)
            row.append(six_text([(have[s], path_text(*ends[s], have[s])) if s in pick else None
                                 for s in range(6)]))
        rows.append(lst(row))
    return lst(rows)


def ident(name):
    w = re.sub(r"[^0-9A-Za-z]+", " ", name).split()
    s = "".join(x[:1].upper() + x[1:] for x in w) or "Puzzle"
    return s if s[0].isalpha() else "P" + s


def head(z, module, text):
    out = [f"import BoxPuzzleCheck\n\n/-!\n{z.title}.\n"]
    if z.note:
        out.append(z.note + "\n")
    out.append(text.strip() + "\n-/\n")
    out.append(f"namespace {module}\n\nopen BoxPuzzle GridMotion GridMotion.Line\n")
    out.append("/-- " + "; ".join(f"part {i} is {name}" for i, name in enumerate(z.names))
               + f". Sizes are in {z.unit}. -/")
    out.append("def parts : List Part := [")
    for i, bs in enumerate(z.boxes):
        rows = ",\n".join("    ⟨" + ", ".join(num(v) for v in b) + "⟩" for b in bs)
        out.append(f"  ⟨{'true' if i == 0 else 'false'}, [\n{rows}]⟩" + ("," if i < z.n - 1 else "]\n"))
    out.append("/-- The shift of every part at the start. -/")
    out.append(f"def start : Stop := {stop_text(z.start)}\n")
    return out


REACH = "Glide (rules parts {also}) (Loose parts) (marks start.at : Place Real) b"


def far(z, rooms, L, g):
    """In which rooms part g is held, by which part, and how far it gets. None if it gets away."""
    hold, d = [], 0
    for r in range(len(rooms)):
        best = None
        for j in range(z.n):
            if j == g:
                continue
            m = [max(-int(L[r][k, g, j]), -int(L[r][k, j, g])) for k in range(3)]
            if max(m) < -(NO // 2) and (best is None or max(m) < best[0]):
                best = (max(m), j)
            if j == 0 and best and best[1] == 0:
                break
        if best is None:
            return None
        hold.append(best[1])
        d = max(d, best[0], 0)
    return hold, d


def held_text(z, rooms, hold, g, d):
    out = []
    for r, walls in enumerate(rooms):
        j = hold[r]
        ps = []
        for k in range(3):
            ps += [lst(path(z.n, edges_of(walls), g, j, k, -d)),
                   lst(path(z.n, edges_of(walls), j, g, k, -d))]
        out.append(f"({j}, {lst(ps)})")
    return lst(out)


def rooms_text(rooms):
    return ("/-- The rooms, each given by its walls. A wall `⟨i, j, x, g⟩` says that the shift of part `i` plus "
            "`g` is\nat most the shift of part `j` along the axis. -/\ndef rooms : List (List Link) := [\n"
            + ",\n".join("  " + lst(lk(l) for l in S) for S in rooms) + "]\n")


def cert_text(z, r, walls, tree, name):
    keys = knowns(tree, [])
    L = closure(z.n, walls)
    known = [(i, j, k, int(L[k, i, j])) for i, j, k in keys]
    paths = [lst(path(z.n, edges_of(walls), i, j, k, g)) for i, j, k, g in known]
    return (f"def {name} : Cert := ⟨{lst(lk(l) for l in known)},\n  {lst(paths)},\n  "
            f"{Writer(keys).tree(tree)}⟩\n")


def whole_map(z, s, module, graph=40):
    """Lean text for the exact map that the search `s` found."""
    rooms, n = s.rooms, z.n
    also = lst(lst(lk(l) for l in ls) for ls in z.also)
    reach = REACH.format(also="also" if z.also else "[]")
    al = "also" if z.also else "[]"
    facts = [f"The start can reach {len(rooms)} room{'s' if len(rooms) > 1 else ''} and nothing else, by continuous "
             "sliding of all parts at once. A room is a set of\narrangements given by differences of shifts."]
    body = []
    if z.also:
        body.append(f"/-- Further demands. Of each list at least one link holds at all times. -/\n"
                    f"def also : List (List Link) := {also}\n")
    body.append(rooms_text(rooms))
    for r in range(len(rooms)):
        body.append(cert_text(z, r, rooms[r], s.trees[r], f"c{r}"))
    body.append(f"theorem shut : closedAll parts {al} rooms rooms {lst(f'c{r}' for r in range(len(rooms)))} = true := "
                "by\n  by_kernel\n")
    legal = []
    for r, walls in enumerate(rooms):
        L = s.L[r]
        ed = edges_of(walls)
        gaps = gaps_text(z, lambda i, j, k: int(L[k, i, j]) if L[k, i, j] > NO // 2 else None,
                         lambda i, j, k, g: lst(path(n, ed, i, j, k, g)))
        picks = []
        for ls in z.also:
            for a, (i, j, k, g) in enumerate(ls):
                if L[k, i, j] >= g:
                    picks.append(f"({a}, {lst(path(n, ed, i, j, k, g))})")
                    break
        legal.append(f"  ({gaps}, {lst(picks)})")
    body.append(f"theorem legal : legalAll parts {al} rooms [\n" + ",\n".join(legal) + "] = true := by\n  by_kernel\n")
    joins = []
    for r in range(1, len(rooms)):
        p, t = s.joins[r]
        joins.append(f"({r - 1 - p}, {stop_text(t)})")
    body.append(f"theorem join : joined parts start [{lst(lk(l) for l in rooms[0])}] (rooms.drop 1) [\n  "
                + ",\n  ".join(joins) + "] = true := by\n  by_kernel\n")
    body.append(f"""/-- **The map.** A motion leads from the start to the arrangement `b` exactly when `b` lies in one of the
rooms and part 0 is where it was. -/
theorem map (b : Place Real) : {reach} ↔
    (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b :=
  exact_map (closedAll_sound shut) (legalAll_sound legal) (by by_kernel) join b
""")
    names = ["map"]
    R = len(rooms)
    if 1 < R <= graph:
        nbs, mss = [], []
        for a in range(R):
            nb, ms = [], []
            for b in range(a + 1, R):
                C = closure(n, rooms[a] + rooms[b])
                if C is None:
                    p, k, rs = loop(n, rooms[a] + rooms[b])
                    ms.append(f".apart {p} .{AX[k]} {lst(rs)}")
                else:
                    nb.append(str(b))
                    ms.append(f".touch {stop_text(s.point(C))}")
            nbs.append(lst(nb))
            mss.append("  " + lst(ms))
        body.append(f"/-- For every room the later rooms that touch it. -/\ndef near : List (List Nat) :=\n  {lst(nbs)}\n")
        body.append("theorem touching : touchRows parts start 0 rooms near [\n" + ",\n".join(mss)
                    + "] = true := by\n  by_kernel\n")
        body.append("""/-- **The graph of the map.** Two rooms have an arrangement in common exactly when `near` says so. -/
theorem map_graph {m n : Nat} {r q : List Link} {nb : List Nat} (mn : m < n) (hr : rooms.get? m = some r)
    (hq : rooms.get? n = some q) (hn : near.get? m = some nb) :
    (∃ b : Place Real, (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ In r b ∧ In q b) ↔ n ∈ nb := by
  have h := graph (T := Real) rooms 0 near _ touching m n r q nb mn hr hq hn
  rwa [Nat.zero_add] at h
""")
        names.append("map_graph")
        facts.append(f"The file also says which rooms touch, {sum(len(x) - 1 for x in [[0]] ) + sum(1 for a in nbs for c in a.strip('[]').split(',') if c)} pairs.")
    if z.goal:
        hit = None
        for r in range(R):
            C = closure(n, rooms[r] + z.goal)
            if C is not None:
                hit = (r, s.point(C))
                break
        body.append(f"/-- The goal: part `i` shifted by `g` is not ahead of part `j`, for every `⟨i, j, x, g⟩`. -/\n"
                    f"def goal : List Link := {lst(lk(l) for l in z.goal)}\n")
        if hit:
            facts.append("The goal can be reached.")
            body.append(f"""/-- **The goal can be reached.** -/
theorem solvable : ∃ b, {reach} ∧ In goal b :=
  reaches (s := {stop_text(hit[1])})
    map (k := {hit[0]}) rfl (by by_kernel)
""")
            names.append("solvable")
        else:
            facts.append("The goal can never be reached.")
            miss = []
            for r in range(R):
                p, k, rs = loop(n, z.goal + rooms[r])
                miss.append(f"({p}, .{AX[k]}, {lst(rs)})")
            body.append(f"""theorem miss : missAll goal rooms [
  {", ".join(miss)}] = true := by
  by_kernel

/-- **The goal can never be reached.** -/
theorem impossible : ¬ ∃ b, {reach} ∧ In goal b := fun ⟨b, g, h⟩ =>
  let ⟨_, r, m, i⟩ := (map b).1 g
  never (closedAll_sound shut) (missAll_sound miss) g ⟨r, m, within_marks (by
    revert r; exact fun _ _ _ => by assumption)⟩ h
""" if False else f"""theorem miss : missAll goal rooms [
  {", ".join(miss)}] = true := by
  by_kernel

/-- **The goal can never be reached.** -/
theorem impossible : ¬ ∃ b, {reach} ∧ In goal b := fun ⟨_, g, h⟩ =>
  never (closedAll_sound shut) (missAll_sound miss) g ⟨_, .head _, within_marks (by by_kernel)⟩ h
""")
            names.append("impossible")
    if z.out:
        end = None
        for r in range(R):
            fin = s.L[r] > NO // 2
            both = fin & fin.transpose(0, 2, 1)
            if all(any(not both[k, g, j] for k in range(3)) for g in z.out for j in range(n) if j != g):
                end = r
                break
        if end is not None:
            v = [[0] * 3 for _ in range(n)]
            for k in range(3):
                order, left = [], list(range(n))
                while left:           # classes in an order in which no finite link points backwards
                    for a in left:
                        cls = [x for x in left if both[k, a, x]]
                        if all(not fin[k, x, y] for y in cls for x in left if x not in cls):
                            break
                    order.append(cls)
                    left = [x for x in left if x not in cls]
                zero = next(a for a, cls in enumerate(order) if 0 in cls)
                for a, cls in enumerate(order):
                    for x in cls:
                        v[x][k] = a - zero
            names.append("comes_out")
            facts.append(f"{' and '.join(z.names[g] for g in z.out)} can come out.")
            body.append(f"""/-- **The goal parts come out.** They can get more than any distance `d` away from every other part. -/
theorem comes_out (d : Nat) : ∃ b, {reach} ∧
    ∀ g, g ∈ {lst(map(str, z.out))} → Away parts d g b :=
  escapes (s := {stop_text(s.point(s.L[end]))})
    (v := {stop_text(v)}) map (k := {end}) rfl (by by_kernel) d
""")
        else:
            for g in z.out:
                h = far(z, rooms, s.L, g)
                if h is None:
                    continue
                body.append(locked_text(z, rooms, h, g, reach))
                facts.append(f"{z.names[g]} can never come out.")
                names.append(f"locked_{g}")
                break
    text = "\n".join(facts)
    return "\n".join(head(z, module, text) + body + [f"#print axioms {x}" for x in names] + [f"\nend {module}\n"])


def locked_text(z, rooms, h, g, reach):
    hold, d = h
    js = sorted(set(hold))
    say = (f"{z.names[g]} never gets more than {d} {z.unit} away from "
           + " and ".join(z.names[j] for j in js) + ", along every axis.")
    if len(js) == 1:
        return f"""theorem hold_{g} : heldAll {g} [{js[0]}] {d} rooms {held_text(z, rooms, hold, g, d)} = true := by
  by_kernel

/-- **{z.names[g]} never comes out.** {say} -/
theorem locked_{g} (b : Place Real) (h : {reach}) :
    Held {g} {js[0]} {d} b :=
  locked_by (closedAll_sound shut) hold_{g} rfl (by by_kernel) h
"""
    return f"""theorem hold_{g} : heldAll {g} {js} {d} rooms {held_text(z, rooms, hold, g, d)} = true := by
  by_kernel

/-- **{z.names[g]} never comes out.** At every time one of the named parts is at most {d} {z.unit} away from it. -/
theorem locked_{g} (b : Place Real) (h : {reach}) :
    ∃ j, j ∈ {js} ∧ Held {g} j {d} b :=
  locked (closedAll_sound shut) hold_{g} rfl (by by_kernel) h
"""


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("parts")
    ap.add_argument("--certificate")
    ap.add_argument("-o", "--out")
    ap.add_argument("--module")
    ap.add_argument("--limit", type=int, default=2000, help="largest number of rooms for the small search")
    ap.add_argument("--graph", type=int, default=40, help="no graph of touching rooms beyond this many rooms")
    a = ap.parse_args(argv)
    z = Puzzle(json.loads(pathlib.Path(a.parts).read_text()))
    module = a.module or ident(z.title)
    t = time.time()
    if a.certificate:
        text = engine_text(z, pathlib.Path(a.certificate).read_text(), module)
    else:
        s = Search(z, a.limit, log=True).run()
        text = whole_map(z, s, module, a.graph)
        print(f"{z.title}: {len(s.rooms)} rooms, {sum(map(len, s.rooms))} walls, "
              f"{sum(map(size, s.trees))} tree nodes, {time.time() - t:.1f} s", file=sys.stderr)
    if a.out:
        pathlib.Path(a.out).write_text(text)
    else:
        print(text)


if __name__ == "__main__":
    main()
