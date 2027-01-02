# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Turn a list of rules into a box of plates and rods, with files for a 3D printer.

A puzzle has pieces that are in or out. A rule names at most three pieces, for example
"1 in or 2 out or 4 in", and asks for at least one of its choices. A move changes one piece
and has to keep every rule. Every piece becomes a plate and every rule becomes a rod.

    py -3 -B lab/rod_box.py "1 in or 2 out or 3 in" "2 in or 3 out"            check only
    py -3 -B lab/rod_box.py --example --out FOLDER                             write STL files

Proved in Lean: the solids of `proof_box` play exactly the puzzle of the rules when every part
slides by whole cells and never turns (`rules_box` in proofs/PlatesOnRods.lean). Parts with gaps
that only slide do the same, as long as the gap times one more than the number of moving parts is
less than a cell (`printed_iff_whole` in proofs/GridMotion.lean).

Checked here, for the box you ask for: `print_box` adds handles, guides and open ends, and its
parts have the same places and the same collisions as those of `proof_box`. For small boxes
`differences` also lists every arrangement and compares it with the rules. The printed pieces lie
inside their cells, can be put in from above, and have closed meshes that do not cross themselves.

Only estimated: how far loose parts can turn (`turning`). Nothing has been printed, and nobody
has held or played such a box.
"""
import argparse
import re
from bisect import bisect_left
from collections import Counter, deque, namedtuple
from itertools import combinations, permutations, product
from pathlib import Path

import numpy as np

# parts: name -> cells. size: lowest and highest cell of the outside. The parts are in `hollow`.
# A box to print has `walls` with free space around them instead, and the columns of its `bars`.
Box = namedtuple("Box", "parts size hollow walls bars", defaults=(None, None, None))

# No three rules on four pieces give a longer shortest solution (LONGEST in lab/rule_puzzles.py).
EXAMPLE = ["1 in or 2 out", "1 out or 2 in or 3 out", "3 in or 4 out"]


# ---------------------------------------------------------------- rules

def read_rule(text):
    """"1 in or 2 out" becomes ((0, True), (1, False)). In is the position `true` of the proof."""
    rule = []
    for part in re.split(r"\s+or\s+", text.strip().lower()):
        word = re.fullmatch(r"(\d+)\s+(in|out)", part)
        if not word or word[1] == "0":
            raise ValueError(f'Write a rule like "1 in or 2 out or 4 in", not "{text}"')
        rule.append((int(word[1]) - 1, word[2] == "in"))
    return tuple(rule)


def write_rule(rule):
    return " or ".join(f"{i + 1} {'in' if b else 'out'}" for i, b in rule)


def legal_positions(n, rules):
    return {p for p in product((False, True), repeat=n)
            if all(any(p[i] == b for i, b in rule) for rule in rules)}


def flip(position, i):
    return position[:i] + (not position[i],) + position[i + 1:]


def show(position):
    return " ".join("in" if b else "out" for b in position)


def longest(n, rules):
    """The positions of a shortest solution that is as long as possible."""
    legal, best = legal_positions(n, rules), []
    for start in sorted(legal):
        before, todo = {start: None}, deque([start])
        while todo:
            p = todo.popleft()
            for q in (flip(p, i) for i in range(n)):
                if q in legal and q not in before:
                    before[q] = p
                    todo.append(q)
        way = [p]
        while before[way[-1]] is not None:
            way.append(before[way[-1]])
        if len(way) > len(best):
            best = way[::-1]
    return best


# ---------------------------------------------------------------- the solids of the proof

def proof_box(n, rules):
    """`Plan.hollow`, `Plan.rod` and `Plan.plate` of proofs/PlatesOnRods.lean, cell by cell.

    A cell is (x, y, z). Rods run along y and z points up. Plate i fills layer 3i+1 when its
    piece is out and layer 3i+2 when it is in. Every rod has a lane of eight columns.
    """
    m = len(rules)
    if any(len(c) > 3 or any(not 0 <= i < n for i, _ in c) for c in rules):
        raise ValueError("A rule names at most three of the pieces.")

    def arm(r, y):
        c = rules[r]
        sharp = not any((i, not b) in c for i, b in c)
        return sharp and any(y == 3 * i + (1 if b else 2) for i, b in c)

    def stop(r, k, i):
        long = rules[r] * 3
        return k < len(long) and long[k][0] == i

    def window(x, z):
        return 0 <= x < 8 * m and 2 <= x % 8 <= 3 and 0 <= z <= 1

    def hollow(x, y, z):
        return (0 <= y < 3 * n and y % 3 != 0 and -1 - y // 3 <= x <= 8 * m
                and -1 <= z <= 3 + n - y // 3
                or 0 <= y <= 3 * n and y % 3 == 0 and window(x, z)
                or y in (-1, 3 * n + 1) and 0 <= x < 8 * m and 2 <= x % 8 <= 5 and 0 <= z <= 1
                or y <= -2 and -1 - x // 8 <= y and window(x, z)
                or 3 * n + 2 <= y <= 3 * n + m - x // 8 and window(x, z))

    def rod(r, x, y, z):
        a = x - 8 * r
        return z == 0 and (a == 2 and -1 - r <= y <= 3 * n + m - r
                           or y in (-1, 3 * n + 1) and a in (3, 4)
                           or arm(r, y) and a in (0, 1, 3, 4)
                           or not rules[r] and y == -1 and a in (5, 6))

    def plate(i, x, y, z):
        r, a = divmod(x, 8)
        inside = 0 <= x < 8 * m
        return (y == 3 * i + 1 and -1 - i <= x <= 8 * m and -1 <= z <= 3 + n - i
                and (not inside or z == -1 or z >= 2 or a >= 6
                     or (a <= 1 or a >= 4) and not any(stop(r, k, i) for k in range(3))
                     or a == 0 and z == 0 and stop(r, 0, i)
                     or a == 5 and z == 0 and stop(r, 1, i)
                     or a in (0, 5) and z == 1 and stop(r, 2, i)))

    size = (-1 - n, -1 - m, -2), (8 * m + 1, 3 * n + m + 1, n + 4)
    cells = list(product(*(range(a, b + 1) for a, b in zip(*size))))
    parts = {f"plate {i + 1}": frozenset(c for c in cells if plate(i, *c)) for i in range(n)}
    parts.update((f"rod {r + 1}", frozenset(c for c in cells if rod(r, *c))) for r in range(m))
    return Box(parts, size, hollow=frozenset(c for c in cells if hollow(*c)))


# ---------------------------------------------------------------- the box to print

def print_box(n, rules, ends=2):
    """The plates and rods of `proof_box` in a box that a hand can use.

    Changed: all plates are equally high. The end walls are `ends` cells thick and open, and the
    rods stick out of them by two cells. The heads of a rod are as wide as its arms, so a rolled
    arm still fits through every plate. The back head is twice as thick as the front head, so a
    rod does not fit in the wrong way round. Every plate has a stem that goes up through a slot
    and ends in a long bar. The bar runs in a groove on top, keeps the plate straight, and is
    the handle. It is level with the front when the piece is out and with the back when it is in.
    """
    if not all(rules):
        raise ValueError("No position can keep an empty rule.")
    old, m = proof_box(n, rules).parts, len(rules)
    right = max(8 * m, 3 * n - 2)
    pitch = (right + 2) // n
    wide = min(pitch - 1, 5)
    bars = [range(i * pitch - 1, i * pitch - 1 + wide) for i in range(n)]
    front, back = -1 - ends, 3 * n + 2 + ends
    size = (-1 - n, front, -2), (right + 1, back, 5)

    def hollow(x, y, z):
        if z == 5:
            return any(x in bar for bar in bars)
        if 0 <= y < 3 * n and y % 3:
            return (-1 - y // 3 <= x <= right and -1 <= z <= 3) or z == 4 and x in bars[y // 3]
        room = y in (-1, 3 * n + 1, 3 * n + 2)
        return 0 <= x < 8 * m and 0 <= z <= 1 and (x % 8 <= 5 if room else 2 <= x % 8 <= 3)

    parts = {}
    for i in range(n):
        y, cells = 3 * i + 1, {c for c in old[f"plate {i + 1}"] if c[2] <= 3}
        cells |= {(x, y, z) for x in range(8 * m, right + 1) for z in range(-1, 4)}
        cells |= {(x, y, 4) for x in bars[i]}
        cells |= set(product(bars[i], range(front, back), (5, 6)))
        parts[f"plate {i + 1}"] = frozenset(cells)
    for r in range(m):
        cells = {c for c in old[f"rod {r + 1}"] if 0 <= c[1] <= 3 * n}
        cells |= {(8 * r + 2, y, 0) for y in range(front - 2, back + 3)}
        cells |= {(8 * r + a, y, 0) for a in range(5) for y in (-1, 3 * n + 1, 3 * n + 2)}
        parts[f"rod {r + 1}"] = frozenset(cells)
    block = product(*(range(a, b + 1) for a, b in zip(*size)))
    return Box(parts, size, walls=frozenset(c for c in block if not hollow(*c)), bars=bars)


# ---------------------------------------------------------------- places and collisions

def places(box, shape):
    """All places of a part that is alone in the box, as shifts from its first place.

    In a closed hollow every shift is tried, near or far. In a box with open ends the part is
    moved cell by cell from its first place, up to three cells away.
    """
    shape = sorted(shape)
    if box.hollow:
        shifts = ((x - shape[0][0], y - shape[0][1], z - shape[0][2]) for x, y, z in box.hollow)
        return sorted((a, b, c) for a, b, c in shifts
                      if all((x + a, y + b, z + c) in box.hollow for x, y, z in shape))
    found, todo = {(0, 0, 0)}, [(0, 0, 0)]
    while todo:
        d = todo.pop()
        for axis, step in product(range(3), (-1, 1)):
            e = tuple(v + step * (k == axis) for k, v in enumerate(d))
            if e not in found and max(map(abs, e)) <= 3 and not any(
                    (x + e[0], y + e[1], z + e[2]) in box.walls for x, y, z in shape):
                found.add(e)
                todo.append(e)
    return sorted(found)


def stand(box):
    """For every part its places, and for every place the filled cells as the bits of a number."""
    bit = {}
    result = {}
    for name, shape in box.parts.items():
        result[name] = {}
        for a, b, c in places(box, shape):
            filled = 0
            for x, y, z in shape:
                filled |= 1 << bit.setdefault((x + a, y + b, z + c), len(bit))
            result[name][a, b, c] = filled
    return result


def same_contacts(first, second):
    """Compare the places of every part and the collisions of every two parts in two boxes.

    An arrangement is legal when no two parts collide. So if this list is empty, the two boxes
    have the same arrangements and the same moves, however many parts move at once.
    """
    one, two = stand(first), stand(second)
    wrong = [f"{name} has other places" for name in one if list(one[name]) != list(two[name])]
    for p, q in combinations(one, 2) if not wrong else ():
        if any(bool(one[p][d] & one[q][e]) != bool(two[p][d] & two[q][e])
               for d in one[p] for e in one[q]):
            wrong.append(f"{p} and {q} collide in other places")
    return wrong


def arrange(box, position):
    """One legal arrangement with this position of the plates: the shift of every part."""
    used, shift = 0, {}
    for name, spots in stand(box).items():
        if name.startswith("plate"):
            d = (0, int(position[int(name[6:]) - 1]), 0)
        else:
            d = next(d for d in spots if not spots[d] & used)
        used |= spots[d]
        shift[name] = d
    return shift


def wrong_ways_in(box, name):
    """Turn a part like a cube in all ways and try it everywhere. Count the other ways it fits."""
    shape, found = box.parts[name], set()
    low, high = ([f(c[k] for c in shape) for k in range(3)] for f in (min, max))
    for order in permutations(range(3)):
        for sign in product((1, -1), repeat=3):
            even = order in ((0, 1, 2), (1, 2, 0), (2, 0, 1))
            if (sign[0] * sign[1] * sign[2] == 1) != even:
                continue
            turned = [tuple(s * c[k] for s, k in zip(sign, order)) for c in shape]
            base = [min(c[k] for c in turned) for k in range(3)]
            turned = [tuple(v - b for v, b in zip(c, base)) for c in turned]
            for d in product(*(range(low[k] - 2, high[k] + 3 - max(c[k] for c in turned))
                               for k in range(3))):
                cells = frozenset((x + d[0], y + d[1], z + d[2]) for x, y, z in turned)
                if not cells & box.walls:
                    found.add(cells)
    return len(found) - len(places(box, shape))


def differences(box, n, rules):
    """List every arrangement of the box and compare its play with the rules.

    Returns the differences in words. An empty list means: the plates show exactly the legal
    positions, the rods can always be rearranged while the plates rest, and one plate can slide
    exactly when the move is legal. Groups of parts that slide together are tried as well.
    """
    stands = stand(box)
    names = [f"plate {i + 1}" for i in range(n)]
    names += [name for name in box.parts if name not in names]
    spots = [list(stands[name]) for name in names]
    wrong = [f"{names[i]} can stand at {d}" for i in range(n) for d in spots[i]
             if d not in ((0, 0, 0), (0, 1, 0))]
    if wrong:
        return wrong

    fits = [((), 0)]
    for name in names:
        fits = [(a + (k,), used | m) for a, used in fits
                for k, m in enumerate(stands[name].values()) if not used & m]
    fits = {a for a, _ in fits}
    reading = {a: tuple(spots[i][a[i]][1] == 1 for i in range(n)) for a in fits}
    legal = legal_positions(n, rules)
    shown = set(reading.values())
    wrong = [f"the box shows the illegal position {show(p)}" for p in sorted(shown - legal)]
    wrong += [f"the box cannot show the legal position {show(p)}" for p in sorted(legal - shown)]

    # ahead[p][k][axis]: the place one cell further along the axis
    ahead = [[[spot.index(e) if (e := tuple(c + (j == axis) for j, c in enumerate(d))) in spot
               else None for axis in range(3)] for d in spot] for spot in spots]
    slides, links = set(), {a: [] for a in fits}
    for a in fits:
        for axis in range(3):
            free = [p for p, k in enumerate(a) if ahead[p][k][axis] is not None]
            for count in range(1, len(free) + 1):
                for group in combinations(free, count):
                    b = tuple(ahead[p][k][axis] if p in group else k for p, k in enumerate(a))
                    if b not in fits:
                        continue
                    if count == 1 and group[0] >= n:
                        links[a].append(b)
                        links[b].append(a)
                    elif reading[a] != reading[b]:
                        slides.add((reading[a], reading[b], count == 1))

    seen, groups = set(), Counter()
    for a in sorted(fits):
        if a in seen:
            continue
        groups[reading[a]] += 1
        todo = [a]
        seen.add(a)
        while todo:
            for b in links[todo.pop()]:
                if b not in seen:
                    seen.add(b)
                    todo.append(b)
    wrong += [f"the rods are stuck in {k} separate groups at {show(p)}"
              for p, k in sorted(groups.items()) if k > 1]

    single = {(x, y) for x, y, alone in slides if alone}
    for x in sorted(legal):
        for i in range(n):
            y = flip(x, i)
            if y in legal and not x[i] and (x, y) not in single:
                wrong.append(f"the move from {show(x)} to {show(y)} is missing")
    for x, y, alone in sorted(slides):
        if not by_steps(x, y, legal):
            wrong.append(f"the box moves from {show(x)} to {show(y)} against the rules")
    return wrong


def by_steps(x, y, legal):
    """Can the pieces that differ be changed one after the other, each move being legal?"""
    if x not in legal or y not in legal:
        return False
    return x == y or any(x[i] != y[i] and by_steps(flip(x, i), y, legal) for i in range(len(x)))


# ---------------------------------------------------------------- solids with gaps

class Solid:
    """Filled blocks between grid planes. `at[a]` are the planes of axis a in micrometres."""

    def __init__(self, cells, cell, trim):
        """A union of cells. Every outside face of the union moves in by `trim`."""
        cells = np.array(sorted(cells))
        low = cells.min(0)
        full = np.zeros(cells.max(0) - low + 1, bool)
        full[tuple((cells - low).T)] = True
        self.at = []
        for a in range(3):
            old = np.moveaxis(full, a, 0)
            new = np.zeros((2 * len(old) + 1,) + old.shape[1:], bool)
            new[1::2] = old                          # the middle of a cell
            new[2:-1:2] = old[:-1] & old[1:]         # the seam of two cells
            full = np.moveaxis(new, 0, a)
            seams = (int(low[a]) + np.arange(len(old) + 1)) * cell
            self.at.append(sorted([*(seams - trim).tolist(), *(seams + trim).tolist()]))
        self.full = full

    def moved(self, step=(0, 0, 0)):
        """A copy that is moved by a step in micrometres."""
        twin = object.__new__(Solid)
        twin.at, twin.full = [[v + d for v in p] for p, d in zip(self.at, step)], self.full.copy()
        return twin

    def plane(self, a, v):
        """Make v a grid plane of axis a."""
        at, k = self.at[a], bisect_left(self.at[a], v)
        if k < len(at) and at[k] == v:
            return
        outside = k in (0, len(at))
        slab = np.zeros_like(self.full.take([0], a)) if outside else self.full.take([k - 1], a)
        one, two = np.split(self.full, [min(k, len(at) - 1)], a)
        self.full = np.concatenate([one, slab, two], a)
        at.insert(k, v)

    def fill(self, box, value):
        """Fill (True) or cut (False) the block ((x0, x1), (y0, y1), (z0, z1))."""
        for a, ends in enumerate(box):
            for v in ends:
                self.plane(a, v)
        self.full[tuple(slice(at.index(lo), at.index(hi)) for at, (lo, hi) in zip(self.at, box))] = value

    def between(self, low, high):
        """A copy of the slice between two heights."""
        twin = self.moved()
        for v in (low, high):
            twin.plane(2, v)
        twin.full[:, :, :twin.at[2].index(low)] = False
        twin.full[:, :, twin.at[2].index(high):] = False
        return twin.tidy()

    def tidy(self):
        """Drop grid planes that separate nothing."""
        for a in range(3):
            slabs = np.moveaxis(self.full, a, 0)
            last = [np.zeros_like(slabs[0])]
            keep = []
            for k, slab in enumerate([*slabs, last[0]]):
                if (slab != last[0]).any():
                    keep.append(k)
                    last[0] = slab
            self.full = np.moveaxis(slabs[keep[:-1]], 0, a)
            self.at[a] = [self.at[a][k] for k in keep]
        return self

    def on(self, at):
        """The filled blocks on a finer grid."""
        full = self.full
        for a in range(3):
            k = np.searchsorted(self.at[a], at[a][:-1], "right") - 1
            inside = (k >= 0) & (k < full.shape[a])
            full = full.take(np.where(inside, k, 0), a)
            full = full & inside.reshape([-1 if b == a else 1 for b in range(3)])
        return full

    def volume(self):
        x, y, z = (np.diff(at) for at in self.at)
        return int((self.full * (x[:, None, None] * y[:, None] * z)).sum())

    def triangles(self):
        """The surface as triangles that turn to the left when they are seen from outside."""
        found = []
        for a in range(3):
            b, c = (a + 1) % 3, (a + 2) % 3
            full = self.full.transpose(a, b, c)
            full = np.concatenate([np.zeros_like(full[:1]), full, np.zeros_like(full[:1])])
            for up in (False, True):
                k, i, j = np.nonzero(full[:-1] & ~full[1:] if up else ~full[:-1] & full[1:])
                quad = np.empty((len(k), 4, 3), np.int64)
                for n, (di, dj) in enumerate(((0, 0), (1, 0), (1, 1), (0, 1))):
                    quad[:, n, a] = np.array(self.at[a])[k]
                    quad[:, n, b] = np.array(self.at[b])[i + di]
                    quad[:, n, c] = np.array(self.at[c])[j + dj]
                turn = ((0, 1, 2), (0, 2, 3)) if up else ((0, 2, 1), (0, 3, 2))
                found += [quad[:, t] for t in turn]
        return np.concatenate(found)


def common(solids):
    return [sorted(set().union(*(s.at[a] for s in solids))) for a in range(3)]


def inside(whole, pieces):
    """Do the pieces lie in the whole without overlap? Returns the share that they leave open."""
    at = common([whole, *pieces])
    layers = [piece.on(at) for piece in pieces]
    if (sum(layer.astype(int) for layer in layers) > whole.on(at)).any():
        raise ValueError("Pieces of one part overlap or stick out.")
    return 1 - sum(piece.volume() for piece in pieces) / whole.volume()


def can_lift(upper, lower):
    """Is nothing of the lower piece above any point of the upper piece?"""
    at = common([upper, lower])
    top, under = upper.on(at), lower.on(at)
    return not (np.maximum.accumulate(top, 2) & under).any()


def solid_pieces(box, n, m, cell, gap, press):
    """The pieces to print in the order in which they come out: name -> solid. Sizes in mm.

    Also returns the whole parts: name -> (solid, names of its pieces).

    `gap` is the distance between facing surfaces of two parts that slide. `press` is the distance
    in joints that stay together. The whole box is cut level at the height z = 1.
    """
    c, t, j = round(cell * 1000), round(gap * 500), round(press * 1000)
    h, far = c // 2, 1000 * c
    walls = Solid(box.walls, c, t)
    tray, frame = walls.between(-far, c), walls.between(c, far)
    (x0, front, _), (_, back, _) = box.size
    ends = -1 - front
    for y in ((front - 1) * c // 2, (2 * back + 2 - ends) * c // 2):
        for x in [x0 * c // 2] + [(8 * r + 7) * c for r in range(m)]:
            tray.fill(((x - h, x + h), (y - h, y + h), (c, 2 * c - 2 * j)), True)
            frame.fill(((x - h - j, x + h + j), (y - h - j, y + h + j), (c, 2 * c)), False)

    bars, tops, bases, rods, wholes = {}, {}, {}, {}, {"walls": (walls, ["tray", "frame"])}
    for i in range(n):
        whole = Solid(box.parts[f"plate {i + 1}"], c, t)
        y, left, end = (3 * i + 1) * c, box.bars[i][0] * c, (box.bars[i][-1] + 1) * c
        bar, top, base = whole.between(5 * c, far), whole.between(c, 5 * c), whole.between(-far, c)
        bar.fill(((left, end), (y + t - j, y + c - t + j), (5 * c, 6 * c)), False)
        top.fill(((left + t, end - t), (y + t, y + c - t), (5 * c, 6 * c - j)), True)
        # two tongues in every lane make the halves slide together: one on each half, both in front
        for a in range(6 * c, 8 * m * c, 8 * c):
            b, cut, tongue = a + c, (y, y + h + j), (y + t, y + h)
            base.fill(((a, b), cut, (c - h, c)), False)
            top.fill(((a + t, b - j), tongue, (c - h + j, c)), True)
            top.fill(((b, b + c), cut, (c, c + h)), False)
            base.fill(((b + j, b + c - t), tongue, (c, c + h - j)), True)
        names = f"bar_{i + 1}", f"plate_{i + 1}_top", f"plate_{i + 1}_base"
        bars[names[0]], tops[names[1]], bases[names[2]] = bar, top, base
        wholes[f"plate {i + 1}"] = whole, names
    for r in range(m):
        whole = Solid(box.parts[f"rod {r + 1}"], c, t)
        rod, y, w = whole.moved(), (front - 2) * c + t, c // 6
        for k in range(r + 1):          # rod r has r notches at its front end
            rod.fill((((8 * r + 2) * c, (8 * r + 3) * c), (y + (2 * k + 1) * w, y + (2 * k + 2) * w),
                      (c - t - w, c)), False)
        rods[f"rod_{r + 1}"] = rod
        wholes[f"rod {r + 1}"] = whole, [f"rod_{r + 1}"]
    pieces = {**bars, "frame": frame, **tops, **rods, **bases, "tray": tray}
    for piece in pieces.values():
        piece.tidy()
    return pieces, wholes


# ---------------------------------------------------------------- mesh files

FACET = np.dtype([("normal", "<f4", 3), ("corners", "<f4", (3, 3)), ("extra", "<u2")])


def lay_down(name, mesh):
    """Turn a piece for printing: plates lie flat, bars lie on their top, the rest stays as it is."""
    order, sign = (0, 1, 2), (1, 1, 1)
    if name.startswith("plate"):
        order, sign = (0, 2, 1), (1, -1, 1)
    elif name.startswith("bar"):
        sign = (-1, 1, -1)
    mesh = mesh[:, :, order] * np.array(sign)
    return mesh - mesh.min((0, 1))


def write_stl(path, mesh):
    data = np.zeros(len(mesh), FACET)
    data["normal"] = np.sign(np.cross(mesh[:, 1] - mesh[:, 0], mesh[:, 2] - mesh[:, 0]))
    data["corners"] = mesh / 1000
    with open(path, "wb") as file:
        file.write(b"lab/rod_box.py, millimetres".ljust(80) + len(data).to_bytes(4, "little"))
        file.write(data.tobytes())


def read_stl(path):
    """Read a mesh file and test it. Returns volume in mm3, surface in mm2 and size in mm.

    The mesh has to be closed and turned outward. It cannot cross itself: every two triangles fill
    one rectangle between neighbouring grid planes, and such rectangles meet only at their edges.
    """
    raw = Path(path).read_bytes()
    data = np.frombuffer(raw, FACET, offset=84)
    corners = np.rint(data["corners"].astype(float) * 1000).astype(np.int64)
    points, ids = np.unique(corners.reshape(-1, 3), axis=0, return_inverse=True)
    faces = ids.reshape(-1, 3)
    if int.from_bytes(raw[80:84], "little") != len(faces):
        raise ValueError("The number of triangles is wrong.")

    edges = {}
    for a, b, c in faces.tolist():
        for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
            if edges.setdefault((u, v), w) != w or u == v:
                raise ValueError("An edge belongs to too many triangles.")
    if len(edges) != 3 * len(faces) or any((v, u) not in edges for u, v in edges):
        raise ValueError("The mesh is not closed.")
    seen = set()
    for u, v in edges:
        if u not in seen:                  # walk once around the corner u
            seen.add(u)
            fan, w = 1, edges[u, v]
            while w != v:
                fan, w = fan + 1, edges[u, w]
            edges[u] = fan
    around = Counter(faces.ravel().tolist())
    if any(edges[u] != k for u, k in around.items()):
        raise ValueError("The mesh touches itself at a corner.")

    grid = np.stack([np.unique(corners[:, :, a], return_inverse=True)[1].reshape(-1, 3)
                     for a in range(3)], 2)
    low, high = grid.min(1), grid.max(1)
    if (np.sort(high - low) != (0, 1, 1)).any():
        raise ValueError("A triangle is not half of a grid rectangle.")
    place = np.concatenate([low, high], 1)
    order = np.lexsort(place.T)
    place, missing = place[order], (2 * (low + high) - grid.sum(1))[order]
    pair = len(place) % 2 == 0 and (place[::2] == place[1::2]).all()
    if (not pair or (place[2::2] == place[:-2:2]).all(1).any()
            or (missing[::2] + missing[1::2] != (low + high)[order][::2]).any()):
        raise ValueError("Triangles overlap.")

    p = corners / 1000
    cross = np.cross(p[:, 1] - p[:, 0], p[:, 2] - p[:, 0])
    volume = float((p[:, 0] * cross).sum() / 6)
    if volume <= 0:
        raise ValueError("The mesh is turned inside out.")
    return volume, float(np.linalg.norm(cross, axis=1).sum() / 2), (p.max((0, 1)) - p.min((0, 1)))


# ---------------------------------------------------------------- turning

def rod_limit(n, rule, ends, c=0):
    """The gap, in cells, at which a rod could lean past two stops of its rule."""
    layers = [3 * i + (1 if b else 2) for i, b in rule]
    d, length = max(layers) - min(layers) + 1, 3 * n + 4 + 2 * ends - c
    return max(0, (length - d) / (4 * length + 2 * d))


def ends_needed(n, rules, c, safety=1.5):
    """The thickness of the end walls that keeps every rod straight enough."""
    for ends in range(2, 60):
        if all(rod_limit(n, rule, ends, c) >= safety * c for rule in rules):
            return ends
    raise ValueError("The gap is too large for this cell size.")


def turning(box, n, rules, cell, gap, press):
    """Estimates in cells of how far parts can turn, and what would be too far.

    A rod has one step and one gap on each side of play in the windows, over the length L of the
    box. So it can lean by (1 + 2c)/L for a gap of c cells. To pass two stops that are d layers
    apart it has to lean by (1 - 4c)/(d + 1), because both plates can give way by c. A plate is
    kept straight by its bar. If one end of a plate runs ahead of the other end by 1 - 4c, the
    plate can be in for one rod and out for another.
    """
    c, ends = gap / cell, -1 - box.size[0][1]
    length, wide = box.size[1][1] - box.size[0][1] - c, len(box.bars[0]) - c
    across = max(box.parts["plate 1"])[0] + 2
    return {"gap": c, "rod": min((rod_limit(n, rule, ends, c) for rule in rules), default=.25),
            "glued": across * 2 * c / length, "loose": across * (2 * c / length + 2 * press / cell / wide),
            "plate": 1 - 4 * c}


# ---------------------------------------------------------------- everything together

def build(rules, n=0, cell=6.0, gap=.35, press=.15, bed=220.0, folder=None):
    """Check the box of a list of rules and write its mesh files. Prints what it finds."""
    n = max([n] + [i + 1 for rule in rules for i, _ in rule])
    m = len(rules)
    print(f"{n} plates and {m} rods. {len(legal_positions(n, rules))} of {2 ** n} positions are legal.")
    way = longest(n, rules)
    print(f"Longest shortest solution: {len(way) - 1} moves, from {show(way[0])} to {show(way[-1])}.")
    c = gap / cell
    box = print_box(n, rules, ends_needed(n, rules, c))
    wrong = same_contacts(proof_box(n, rules), box)
    if n + m <= 8:
        wrong += differences(box, n, rules)
    wrong += [f"rod {r + 1} also fits in another way" for r in range(m) if wrong_ways_in(box, f"rod {r + 1}")]
    if wrong:
        raise ValueError("\n".join(wrong))
    print("The box to print has the same places and collisions as the proved box.")
    if (n + m + 1) * gap >= cell:
        print("WARNING: the gap is too large for the theorem on sliding parts with gaps.")

    far = turning(box, n, rules, cell, gap, press)
    print(f"Leaning: a rod could slip past its stops at a gap of {far['rod'] * cell:.2f} mm. The gap is {gap} mm.")
    print(f"Skew: the ends of a plate differ by at most {far['glued'] * cell:.1f} mm with glued bars and "
          f"{far['loose'] * cell:.1f} mm with pressed bars. From {far['plate'] * cell:.1f} mm on the puzzle breaks.")
    if far["rod"] < 1.5 * c or far["glued"] > far["plate"] / 2:
        print("WARNING: parts can turn too far. Take a smaller gap or larger cells.")
    elif far["loose"] > far["plate"] / 2:
        print("WARNING: glue the bars to the plates.")

    pieces, wholes = solid_pieces(box, n, m, cell, gap, press)
    start, c = {"walls": (0, 0, 0), **arrange(box, way[0])}, round(cell * 1000)
    order = dict(pieces)
    for part, (whole, names) in wholes.items():
        inside(whole, [pieces[name] for name in names])
        order.update((name, pieces[name].moved([v * c for v in start[part]])) for name in names)
    if not all(can_lift(a, b) for a, b in combinations(order.values(), 2)):
        raise ValueError("The pieces cannot be lifted out one after the other.")
    print(f"Every piece lies in its cells. Put the pieces in from above, with the plates at {show(way[0])}:")
    print("first the last line of this table, then line by line upward.")
    return box, pieces, table(pieces, bed, folder)


def table(pieces, bed, folder):
    total = []
    print(f"{'piece':14}{'size in mm':>22}{'cm3':>8}{'g full':>8}{'g light':>9}")
    for name, solid in pieces.items():
        mesh = lay_down(name, solid.triangles())
        size = mesh.max((0, 1)) / 1000
        volume = solid.volume() / 1e9
        if folder:
            path = Path(folder) / f"{name}.stl"
            write_stl(path, mesh)
            found, _, seen = read_stl(path)
            if abs(found - volume) > 1e-6 * volume or (abs(seen - size) > 1e-6).any():
                raise ValueError(f"The file of {name} does not match its solid.")
        a, b = (np.cross(mesh[:, k] - mesh[:, 0], mesh[:, 3 - k] - mesh[:, 0]) for k in (1, 2))
        skin = min(volume, np.abs(a).sum() / 2e6 * 1.2)
        grams = volume * .00124, (skin + .15 * (volume - skin)) * .00124
        total.append((volume / 1000, *grams))
        print(f"{name:14}{' x '.join(f'{v:.1f}' for v in size):>22}"
              f"{volume / 1000:8.1f}{grams[0]:8.0f}{grams[1]:9.0f}")
        if max(size[:2]) > bed:
            print(f"WARNING: {name} is larger than the bed of {bed:.0f} mm. Take smaller cells.")
    print(f"{len(pieces)} pieces{'':27}" + "{:8.1f}{:8.0f}{:9.0f}".format(*map(sum, zip(*total))))
    return total


def main():
    parser = argparse.ArgumentParser(description="Build and check a box of plates and rods.")
    parser.add_argument("rules", nargs="*", help='such as "1 in or 2 out or 3 in"')
    parser.add_argument("--example", action="store_true", help="use the built-in rules")
    parser.add_argument("--pieces", type=int, default=0, help="number of pieces")
    parser.add_argument("--cell", type=float, default=6, help="size of a cell in mm")
    parser.add_argument("--gap", type=float, default=.35, help="distance between sliding surfaces in mm")
    parser.add_argument("--press", type=float, default=.15, help="distance in joints in mm")
    parser.add_argument("--bed", type=float, default=220, help="size of the printer bed in mm")
    parser.add_argument("--out", help="folder for the STL files, outside the repository")
    args = parser.parse_args()
    folder = None
    if args.out:
        folder = Path(args.out).resolve()
        if folder.is_relative_to(Path(__file__).resolve().parent.parent):
            parser.error("choose a folder outside the repository")
        folder.mkdir(parents=True, exist_ok=True)
    rules = [read_rule(text) for text in (EXAMPLE if args.example else args.rules)]
    build(rules, args.pieces, args.cell, args.gap, args.press, args.bed, folder)


if __name__ == "__main__":
    main()
