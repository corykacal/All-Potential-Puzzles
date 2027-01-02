"""Exact solver for puzzles made of unit-cube parts that slide.

A part is a list of cubes. A move slides a group of parts any distance along
one axis. Nothing turns while the parts touch. The solver finds every
arrangement that can be reached, the least number of moves until something
comes off, every order in which parts can come off, and every way to fill the
same outline with turned parts.

    python -B lab/apart/solve.py puzzle.txt [--assemblies] [--core D]

A puzzle file lists horizontal layers from the bottom up with a blank line
between them. A letter names the part that owns the cube, a dot is empty and
`o` is a hollow place inside the outline.

Exact terms. A group S is off when it can slide away to infinity in one
straight move. Arrangements in which the smallest box around some group
misses the smallest box around the others count as apart. That group is then
off, and the arrangement is not followed any further. Arrangements that
differ by moving everything together are the same.
"""
import argparse
import itertools
import json
import sys
from functools import lru_cache

BASE = 256                       # offsets are packed as x + BASE*y + BASE^2*z
AXES = (1, BASE, BASE*BASE)
FAR = 10**6                      # "never blocked"


def pack(p):
    return p[0] + BASE*p[1] + BASE*BASE*p[2]


def unpack(v):
    x = (v + 128) % BASE - 128
    v = (v - x)//BASE
    y = (v + 128) % BASE - 128
    return x, y, (v - y)//BASE


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def read_layers(text):
    """Parts and hollow places from layers of letters, bottom layer first."""
    parts, hollow = {}, []
    layers = [b.split("\n") for b in text.strip("\n").split("\n\n")]
    for z, rows in enumerate(layers):
        for y, row in enumerate(reversed(rows)):
            for x, ch in enumerate(row.strip()):
                if ch == "o":
                    hollow.append((x, y, z))
                elif ch != ".":
                    parts.setdefault(ch, []).append((x, y, z))
    return dict(sorted(parts.items())), hollow


def write_layers(parts, hollow=()):
    at = {c: n for n, cells in parts.items() for c in cells}
    at.update({tuple(c): "o" for c in hollow})
    hi = [max(c[d] for c in at) + 1 for d in range(3)]
    return "\n\n".join("\n".join("".join(at.get((x, y, z), ".") for x in range(hi[0]))
                                   for y in reversed(range(hi[1]))) for z in range(hi[2]))


def connected(cells):
    cells = set(cells)
    todo = [next(iter(cells))]
    seen = set(todo)
    while todo:
        x, y, z = todo.pop()
        for q in ((x+1, y, z), (x-1, y, z), (x, y+1, z), (x, y-1, z), (x, y, z+1), (x, y, z-1)):
            if q in cells and q not in seen:
                seen.add(q)
                todo.append(q)
    return len(seen) == len(cells)


class TooMany(Exception):
    """The search met more arrangements than allowed. Nothing is claimed then."""


class Puzzle:
    """The sliding puzzle of some parts that start in their home places."""

    def __init__(self, parts, limit=10**5):
        self.limit = limit              # most arrangements to visit when all exits are wanted
        self.names = list(parts)
        self.cells = [[tuple(c) for c in parts[n]] for n in self.names]
        self.n = len(self.cells)
        self.full = (1 << self.n) - 1
        every = [c for cells in self.cells for c in cells]
        assert len(every) == len(set(every)), "two parts share a cube"
        # Forbidden offsets of q against p, sorted along each line.
        self.lines = {}
        for p in range(self.n):
            for q in range(self.n):
                if p == q:
                    continue
                hit = {tuple(a[i] - b[i] for i in range(3)) for a in self.cells[p] for b in self.cells[q]}
                for d in range(3):
                    lines = {}
                    for h in hit:
                        lines.setdefault(h[:d] + h[d+1:], []).append(h[d])
                    self.lines[p, q, d] = {k: sorted(v) for k, v in lines.items()}
        self.box = [[(min(c[d] for c in cells), max(c[d] for c in cells)) for d in range(3)]
                    for cells in self.cells]
        self.cache = {}
        self.seen = {}

    def free(self, p, q, r):
        """How far p may slide in +x, +y and +z before it meets q at offset r."""
        key = (p, q, r)
        if key not in self.cache:
            at, out = unpack(r), []
            for d in range(3):
                below = [h for h in self.lines[p, q, d].get(at[:d] + at[d+1:], ()) if h < at[d]]
                out.append(at[d] - below[-1] - 1 if below else FAR)
            self.cache[key] = out
        return self.cache[key]

    def moves(self, T, state):
        """Every (group, axis, distance, next state), and every group that is free to leave.

        Only the three forward directions are needed: a group that slides back
        is the same as the others sliding forward.
        """
        inside = list(bits(T))
        steps, leave = [], set()
        for d in range(3):
            gap = {(p, q): self.free(p, q, state[j] - state[i])[d]
                   for i, p in enumerate(inside) for j, q in enumerate(inside) if p != q}
            limits = sorted(set(gap.values()))
            last = max([g for g in limits if g < FAR], default=0) + 1
            for k in range(1, last + 1):
                reach = {p: 1 << p | sum(1 << q for q in inside if q != p and gap[p, q] < k) for p in inside}
                for _ in inside:
                    for p in inside:
                        for q in bits(reach[p]):
                            reach[p] |= reach[q]
                groups = {0}
                for r in set(reach.values()):
                    groups |= {g | r for g in groups}
                groups -= {0, T}
                if k == last:
                    leave |= {(g, d) for g in groups}
                    continue
                for g in groups:
                    new = [s + k*AXES[d] if g >> p & 1 else s for p, s in zip(inside, state)]
                    steps.append((g, d, k, tuple(s - new[0] for s in new)))
                if not groups:
                    break
        return steps, leave

    def apart(self, T, state):
        """Groups with a gap on some axis between their box and the box of the others."""
        inside, out = list(bits(T)), set()
        for d in range(3):
            spans = sorted((self.box[p][d][0] + unpack(s)[d], self.box[p][d][1] + unpack(s)[d], p)
                           for p, s in zip(inside, state))
            top, below = spans[0][1], 1 << spans[0][2]
            for lo, hi, p in spans[1:]:
                if lo > top:
                    out.add((below, d))
                top, below = max(top, hi), below | 1 << p
        return out

    def explore(self, T, starts=None, stop=None, limit=10**7):
        """Breadth-first play of the parts T from home or from given arrangements.

        Returns the number of arrangements and, for each group that can come
        off, the least number of moves and all arrangements where that happens.
        `stop` is a test on groups. The search ends at the first level where a
        group passes it.
        """
        home = (0,)*bin(T).count("1")
        starts = [home] if starts is None else list(starts)
        seen, level, off, depth = set(starts), starts, {}, 0
        while level:
            depth += 1
            following = []
            for state in level:
                split = self.apart(T, state)
                steps, leave = self.moves(T, state)
                for g, d in split or leave:
                    for side in (g, T ^ g):
                        if side not in off or off[side][0] == depth:
                            off.setdefault(side, (depth, set()))[1].add(state)
                if split:
                    continue
                for _, _, _, new in steps:
                    if new not in seen:
                        seen.add(new)
                        following.append(new)
            if stop and any(stop(g) for g in off):
                break
            if len(seen) > limit:
                raise TooMany("more arrangements than the limit")
            level = following
        return len(seen), off

    def exits(self, T):
        """Groups that can come off the assembled parts T, with the least number of moves."""
        if T not in self.seen:
            count, off = self.explore(T, limit=self.limit)
            self.seen[T] = count, {g: v[0] for g, v in off.items()}
        return self.seen[T]

    # ----- the whole take-apart -----

    def separable(self, T=None):
        """Can every part be freed? A group that is stuck stays stuck in every order."""
        T = self.full if T is None else T
        if T & (T-1) == 0:
            return True
        _, off = self.explore(T, stop=lambda g: True)
        if not off:
            return False
        g = next(iter(off))
        return self.separable(g) and self.separable(T ^ g)

    def first_level(self, T=None):
        """Least number of moves until anything is off. None if nothing ever is."""
        _, off = self.explore(self.full if T is None else T, stop=lambda g: True)
        return min((v[0] for v in off.values()), default=None)

    def levels(self, T=None, starts=None, order=None):
        """The least sequence of move counts, each stage going on from where the last ended.

        The first number is as small as possible, then the second, and so on.
        With `order`, single parts come off in that order. Returns the numbers
        and the groups that came off.
        """
        T = self.full if T is None else T
        if T & (T-1) == 0:
            return [], []
        want = None
        if order and bin(T).count("1") > 1:
            one = 1 << order[0]
            want = lambda g: g == one
        _, off = self.explore(T, starts, stop=want or (lambda g: True))
        if want:
            off = {g: v for g, v in off.items() if want(g)}
        if not off:
            return None
        least, best = min(v[0] for v in off.values()), None
        inside = list(bits(T))
        for g, (count, states) in off.items():
            rest = T ^ g
            if count > least or (not want and (bin(g).count("1"), g) > (bin(rest).count("1"), rest)):
                continue
            seq, names = [least], [self.name(g)]
            for side in (rest, g):
                keep = [i for i, p in enumerate(inside) if side >> p & 1]
                cut = {tuple(s[i] - s[keep[0]] for i in keep) for s in states}
                more = self.levels(side, cut, order[1:] if order and side == rest else None)
                if more is None:
                    return None
                seq += more[0]
                names += more[1]
            if best is None or seq < best[0]:
                best = seq, names
        return best

    def family(self, core):
        """All sets of parts that can be off while the part `core` stays (one clump left behind)."""
        seen, todo = {0}, [0]
        while todo:
            gone = todo.pop()
            T = self.full ^ gone
            if T & (T-1) == 0:
                continue
            for g in self.exits(T)[1]:
                if not g >> core & 1 and gone | g not in seen:
                    seen.add(gone | g)
                    todo.append(gone | g)
        return seen

    def orders(self):
        """Number of orders in which single parts come off one clump.

        The last two parts leave each other, which counts once. A stage where
        no single part can come off adds nothing, so 0 means that a group must
        leave as a group at some stage of every play.
        """
        @lru_cache(None)
        def count(T):
            if bin(T).count("1") <= 2:
                return int(bin(T).count("1") < 2 or bool(self.exits(T)[1]))
            off = self.exits(T)[1]
            return sum(count(T ^ 1 << p) for p in bits(T) if 1 << p in off)
        return count(self.full)

    def good_starts(self):
        """Sets of at least two parts that can stand assembled in some complete build."""
        good, todo = {self.full}, [self.full]
        while todo:
            T = todo.pop()
            if bin(T).count("1") < 2:
                continue
            for g in self.exits(T)[1]:
                if g not in good and g & (g-1):
                    good.add(g)
                    todo.append(g)
        return good

    def name(self, mask):
        return "".join(self.names[p] for p in bits(mask))

    def plan(self):
        """One shortest take-apart in words: a list of (group, direction, distance or None for off)."""
        def run(T, start):
            if T & (T-1) == 0:
                return []
            before, level = {start: None}, [start]
            while level:
                following = []
                for state in level:
                    steps, leave = self.moves(T, state)
                    if leave:
                        g, d = min(leave, key=lambda v: (min(bin(v[0]).count("1"), bin(T ^ v[0]).count("1")), v))
                        out = [(T, state, g, d, None)]
                        while before[state]:
                            state, move = before[state]
                            out.append((T, state) + move)
                        out.reverse()
                        inside, end = list(bits(T)), out[-1][1]
                        for side in sorted((g, T ^ g), key=lambda m: -bin(m).count("1")):
                            keep = [s for p, s in zip(inside, end) if side >> p & 1]
                            out += run(side, tuple(s - keep[0] for s in keep))
                        return out
                    for g, d, k, new in steps:
                        if new not in before:
                            before[new] = state, (g, d, k)
                            following.append(new)
                level = following
            raise ValueError("locked for good")
        return run(self.full, (0,)*self.n)

    def words(self):
        out = []
        for T, _, g, d, k in self.plan():
            small = bin(g).count("1") <= bin(T ^ g).count("1")
            side, sign = (g, "+") if small else (T ^ g, "-")
            out.append(f"{self.name(side)} {sign}{'xyz'[d]} " + (str(k) if k else "off"))
        return out


# ---------- every way to fill the outline with turned parts ----------

def rotations():
    """The 24 turns of space that keep the grid."""
    out = []
    for perm in itertools.permutations(range(3)):
        for sign in itertools.product((1, -1), repeat=3):
            flips = sum(perm[i] < perm[j] for i in range(3) for j in range(i))
            if sign[0]*sign[1]*sign[2]*(-1)**flips == 1:
                out.append((perm, sign))
    return out


TURNS = rotations()


def turn(cells, t):
    perm, sign = t
    return [tuple(sign[i]*c[perm[i]] for i in range(3)) for c in cells]


def settle(cells):
    low = [min(c[d] for c in cells) for d in range(3)]
    return tuple(sorted(tuple(c[d] - low[d] for d in range(3)) for c in cells))


def assemblies(parts, must, may=(), cap=10**6):
    """All ways to cover `must` with the turned parts, without leaving must and may.

    Ways that differ by turning the whole outline or by swapping equal parts
    count once. Mirror images count separately.
    """
    cells = list(must) + list(may)
    where = {c: i for i, c in enumerate(cells)}
    need = (1 << len(must)) - 1
    size = [max(c[d] for c in cells) + 1 for d in range(3)]
    names = list(parts)
    shape = [min(settle(turn(parts[n], t)) for t in TURNS) for n in names]
    kinds = sorted(set(shape))
    kind = [kinds.index(s) for s in shape]
    fits = []
    for s in kinds:
        found = set()
        for form in {settle(turn(s, t)) for t in TURNS}:
            span = [max(c[d] for c in form) for d in range(3)]
            for at in itertools.product(*(range(size[d] - span[d]) for d in range(3))):
                mask = 0
                for c in form:
                    i = where.get((c[0]+at[0], c[1]+at[1], c[2]+at[2]))
                    if i is None:
                        break
                    mask |= 1 << i
                else:
                    found.add(mask)
        fits.append(sorted(found))
    # Turns of the outline that keep must and may.
    maps = []
    for t in TURNS:
        moved = turn(cells, t)
        low = [min(c[d] for c in moved) for d in range(3)]
        moved = [where.get(tuple(c[d] - low[d] for d in range(3))) for c in moved]
        if None not in moved and all((i < len(must)) == (j < len(must)) for i, j in enumerate(moved)):
            maps.append(moved)

    def carry(mask, m):
        out = 0
        for i in bits(mask):
            out |= 1 << m[i]
        return out

    def normal(placed):
        return min(tuple(sorted((k, carry(v, m)) for k, v in placed)) for m in maps)

    left = [kind.count(k) for k in range(len(kinds))]
    # Fix the rarest part up to turns of the outline.
    lead = min(range(len(kinds)), key=lambda k: (left[k], len(fits[k])))
    starts = {min(carry(v, m) for m in maps) for v in fits[lead]}
    cover = [[[v for v in f if v >> i & 1] for i in range(len(must))] for f in fits]
    found = set()

    def place(used, placed):
        if len(found) > cap:
            raise TooMany("more assemblies than the cap")
        if not any(left):
            if used & need == need:
                found.add(normal(placed))
            return
        room = need & ~used
        if room:
            best = None
            for i in bits(room):
                options = [(k, v) for k in range(len(kinds)) if left[k] for v in cover[k][i] if not v & used]
                if best is None or len(options) < len(best):
                    best = options
                if len(best) < 2:
                    break
        else:
            k = next(k for k in range(len(kinds)) if left[k])
            best = [(k, v) for v in fits[k] if not v & used]
        for k, v in best:
            left[k] -= 1
            place(used | v, placed + [(k, v)])
            left[k] += 1

    left[lead] -= 1
    for v in sorted(starts):
        place(v, [(lead, v)])
    out = []
    for way in sorted(found):
        spare = {k: [n for n, j in zip(names, kind) if j == k] for k in range(len(kinds))}
        out.append({spare[k].pop(0): [cells[i] for i in bits(v)] for k, v in way})
    return out


def report(parts, hollow=(), core=None, count_assemblies=False):
    """All measured numbers of one puzzle as a dictionary."""
    P = Puzzle(parts)
    out = {"parts": P.n, "cubes": [len(c) for c in P.cells], "hollow": len(hollow),
           "connected": all(connected(c) for c in P.cells)}
    out["first_level"] = P.first_level()
    out["comes_apart"] = P.separable()
    if out["comes_apart"]:
        out["levels"], out["comes_off"] = P.levels()
        out["play"] = P.words()
    try:
        out["arrangements"] = P.exits(P.full)[0]
        if out["comes_apart"]:
            out["orders"] = P.orders()
            out["starts"] = [len(P.good_starts()), 2**P.n - P.n - 1]
        if core is not None:
            c = P.names.index(core)
            out["off_sets"] = sorted((P.name(g) for g in P.family(c)), key=lambda s: (len(s), s))
    except TooMany:
        out["arrangements"] = f"more than {P.limit}"
    if count_assemblies:
        full = [c for cells in P.cells for c in cells]
        ways = assemblies(parts, full, hollow) if not hollow else assemblies(parts, *outline(full, hollow))
        good = [w for w in ways if Puzzle(w).separable()]
        out["assemblies"], out["solutions"] = len(ways), len(good)
        out["solution_levels"] = sorted(Puzzle(w).first_level() for w in good)
    return out


def outline(full, hollow):
    """Cubes that must be filled (seen from outside) and places that may be either.

    A place is free to be empty if it lies inside: none of its six sides is open
    to the outside of the shape.
    """
    solid = set(full) | {tuple(c) for c in hollow}
    hi = [max(c[d] for c in solid) + 2 for d in range(3)]
    outside, todo = {(-1, -1, -1)}, [(-1, -1, -1)]
    while todo:
        c = todo.pop()
        for d in range(3):
            for s in (1, -1):
                q = c[:d] + (c[d]+s,) + c[d+1:]
                if all(-1 <= q[i] < hi[i] for i in range(3)) and q not in solid and q not in outside:
                    outside.add(q)
                    todo.append(q)
    inner = {c for c in solid if not any(c[:d] + (c[d]+s,) + c[d+1:] in outside for d in range(3) for s in (1, -1))}
    inner |= {tuple(c) for c in hollow}
    return sorted(solid - inner), sorted(inner)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("file")
    ap.add_argument("--core", help="list the sets of parts that can be off while this part stays")
    ap.add_argument("--assemblies", action="store_true", help="count all fillings of the outline")
    args = ap.parse_args()
    parts, hollow = read_layers(open(args.file).read())
    json.dump(report(parts, hollow, args.core, args.assemblies), sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
