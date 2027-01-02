"""Independent test of research/universal/branched_tracks.md.

The poses of both machines are listed from their tracks and contacts alone. Components and ranks
of loops over the field with two elements are computed from moves and squares. Nothing is taken
from the proof except the reading: the bars that are in name a position or a step of each part.
"""
import random
import sys
import unittest
from collections import deque
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from branched_tracks import Bars, Machine, has_triangle  # noqa: E402


def legal_poses(ranges, bad):
    """All tuples with entries in `ranges` that avoid the pairs `bad[a, b][p]` for a < b."""
    out = [()]
    for b, places in enumerate(ranges):
        rules = [(a, bad[a, b]) for a in range(b) if (a, b) in bad]
        out = [x + (q,) for x in out for q in places if all((x[a], q) not in r for a, r in rules)]
    return out


def space(ranges, near, bad):
    """Poses, moves as (pose, pose) and squares as four moves."""
    poses = legal_poses(ranges, bad)
    known = set(poses)
    put = lambda x, a, p: x[:a] + (p,) + x[a + 1:]
    moves, squares = [], []
    for x in poses:
        ahead = []
        for a in range(len(ranges)):
            for p in near[a].get(x[a], ()):
                if p > x[a] and put(x, a, p) in known:
                    ahead.append((a, p))
        moves += [(x, put(x, a, p)) for a, p in ahead]
        for (a, p), (b, q) in combinations(ahead, 2):
            if a != b:
                y, z = put(x, a, p), put(x, b, q)
                w = put(y, b, q)
                if w in known:
                    squares.append(((x, y), (y, w), (x, z), (z, w)))
    return poses, moves, squares


def rank(rows):
    """Rank over the field with two elements. Rows are sets of columns."""
    pivots, count = {}, 0
    rows = sorted(rows, key=len)
    for row in rows:
        row = set(row)
        while row:
            p = max(row)
            if p not in pivots:
                pivots[p] = row
                count += 1
                break
            row ^= pivots[p]
    return count


def shape(poses, moves, squares):
    """A component label for each pose, and the number of independent loops of each component."""
    steps = {x: [] for x in poses}
    for m in moves:
        steps[m[0]].append((m[1], m))
        steps[m[1]].append((m[0], m))
    label, tree = {}, set()
    for x in poses:
        if x in label:
            continue
        label[x] = x
        queue = deque([x])
        while queue:
            y = queue.popleft()
            for z, m in steps[y]:
                if z not in label:
                    label[z] = x
                    tree.add(m)
                    queue.append(z)
    # parallel moves of one square are often equal, so merge them before the elimination
    parent = {m: m for m in moves}
    zero = None
    parent[zero] = zero

    def find(m):
        while parent[m] != m:
            parent[m] = parent[parent[m]]
            m = parent[m]
        return m

    def join(a, b):
        a, b = find(a), find(b)
        if a != b:
            if a is zero:
                a, b = b, a
            parent[a] = b

    for m in tree:
        join(m, zero)
    rows = squares
    while True:
        left = []
        for s in rows:
            odd = set()
            for m in s:
                odd ^= {find(m)}
            odd.discard(zero)
            if len(odd) == 1:
                join(odd.pop(), zero)
            elif len(odd) == 2:
                join(*odd)
            elif odd:
                left.append(tuple(odd))
        if len(left) == len(rows):
            break
        rows = left
    free = {}
    for m in moves:
        r = find(m)
        if r is not zero:
            free.setdefault(label[r[0]], set()).add(r)
    number = {r: k for k, r in enumerate(sorted(set().union(*free.values())))} if free else {}
    by = {}
    for s in rows:
        odd = set()
        for m in s:
            odd ^= {find(m)}
        odd.discard(zero)
        if odd:
            by.setdefault(label[next(iter(odd))[0]], []).append({number[m] for m in odd})
    roots = set(label.values())
    return label, {c: len(free.get(c, ())) - rank(by.get(c, [])) for c in roots}


def old_space(machine):
    ranges = [[v for v in range(n) if v not in machine.closed.get(i, set())]
              for i, (n, _) in enumerate(machine.tracks)]
    near = []
    for n, edges in machine.tracks:
        near.append({v: [a + b - v for a, b in edges if v in (a, b)] for v in range(n)})
    return space(ranges, near, machine.apart)


def bar_space(bars):
    bad = {}
    for (a, p), (b, q) in bars.contacts:
        if a > b:
            (a, p), (b, q) = (b, q), (a, p)
        bad.setdefault((a, b), set()).add((p, q))
    return space(bars.places, [{p: [p - 1, p + 1] for p in r} for r in bars.places], bad)


def demands(bars, x):
    """For each part the old positions that are demanded by the bars that are in."""
    out = []
    for row in bars.rows:
        seen = set()
        for b in row:
            if x[b] == (2 if b == row[-1] else 3):
                seen |= set(bars.bars[b][1])
        out.append(frozenset(seen))
    return tuple(out)


PATH = (3, [(0, 1), (1, 2)])
STAR = (4, [(0, 1), (0, 2), (0, 3)])
RING3 = (3, [(0, 1), (1, 2), (2, 0)])
RING4 = (4, [(0, 1), (1, 2), (2, 3), (3, 0)])
RING5 = (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
THETA = (5, [(0, 1), (1, 2), (0, 3), (3, 2), (0, 4), (4, 2)])
LOLLY = (5, [(0, 1), (1, 2), (2, 3), (3, 0), (3, 4)])
K4 = (4, list(combinations(range(4), 2)))
BOWTIE = (5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)])
TRIP = ("NLLL NLSL NRSL NNSL NNSS NNLS RNLS RNRS RNNS RNNL RRNL RRNN RRRN NRRN NLRN NLLN NLLL")
CUBE = (8, [(a, b) for a, b in combinations(range(8), 2) if bin(a ^ b).count("1") == 1])


class BranchedTracks(unittest.TestCase):
    def compare(self, machine, split=None):
        bars = Bars(machine, split)
        for i, (n, edges) in enumerate(machine.tracks):
            size = len(bars.rows[i])
            cut = has_triangle(n, edges) if split is None else split
            self.assertEqual(size, n + len(edges) if cut else n)
            self.assertLessEqual(max(len(bars.places[b]) for b in bars.rows[i]), 4)
            if size > 1 and not machine.closed.get(i):
                self.assertEqual(sum(len(bars.places[b]) for b in bars.rows[i]), 4 * size - 4)
        old = old_space(machine)
        new = bar_space(bars)
        label, loops = shape(*old)
        mark, rings = shape(*new)
        legal = set(old[0])
        # every pose shows a position or a step of each part, and all its corners are legal
        cell = {}
        for x in new[0]:
            cell[x] = demands(bars, x)
            for (n, edges), d in zip(machine.tracks, cell[x]):
                self.assertTrue(len(d) == 1 or any(set(e) == d for e in edges))
            for corner in product(*cell[x]):
                self.assertIn(corner, legal)
        # every cell of the old machine is shown, and by a connected set without loops
        want = {tuple(frozenset((v,)) for v in x) for x in legal}
        want |= {tuple(frozenset((v, w)) for v, w in zip(x, y)) for x, y in old[1]}
        want |= {tuple(frozenset(s) for s in zip(*a, *b)) for a, _, _, b in old[2]}
        self.assertLessEqual(want, set(cell.values()))
        inside = {}
        for x in new[0]:
            inside.setdefault(cell[x], []).append(x)
        quiet = [m for m in new[1] if cell[m[0]] == cell[m[1]]]
        still = [s for s in new[2] if len({cell[x] for m in s for x in m}) == 1]
        names, holes = shape(new[0], quiet, still)
        self.assertEqual(len(set(names.values())), len(inside))
        self.assertEqual(set(holes.values()), {0})
        # components and loops agree through the reading
        pairs = {(mark[x], label[corner]) for x in new[0] for corner in product(*cell[x])}
        self.assertEqual(len(pairs), len(loops))
        self.assertEqual(len(pairs), len(rings))
        for a, b in pairs:
            self.assertEqual(rings[a], loops[b])
        return len(new[0]), sum(loops.values())

    def test_one_part(self):
        for graph in (PATH, STAR, RING3, RING4, RING5, THETA, LOLLY, K4, BOWTIE, CUBE):
            n, edges = graph
            self.assertEqual(self.compare(Machine([graph]))[1], len(edges) - n + 1)
        self.compare(Machine([(1, [])]))
        self.compare(Machine([RING4]), split=True)

    def test_five_joined_rooms_need_new_positions(self):
        """Five bars alone lose one of the six loops of five mutually joined rooms."""
        five = (5, list(combinations(range(5), 2)))
        bars = Bars(Machine([five]), split=False)
        self.assertEqual(sum(shape(*bar_space(bars))[1].values()), 5)
        self.assertEqual(len(five[1]) - 5 + 1, 6)

    def test_round_trip(self):
        """Once around the ring of four rooms, starting and ending with strip 0 alone in."""
        bars = Bars(Machine([RING4]))
        poses, moves, _ = bar_space(bars)
        self.assertEqual(len(poses), 24)
        spot = {frozenset((v,)): 2 * v for v in range(4)}
        spot |= {frozenset((v, (v + 1) % 4)): 2 * v + 1 for v in range(4)}
        near = {x: [] for x in poses}
        for x, y in moves:
            near[x].append(y)
            near[y].append(x)
        start = (3, 1, 1, 1)
        far = {(start, 0): 0}
        queue = deque([(start, 0)])
        while queue:
            x, turn = queue.popleft()
            for y in near[x]:
                step = (spot[demands(bars, y)[0]] - spot[demands(bars, x)[0]] + 4) % 8 - 4
                key = (y, turn + step)
                if abs(key[1]) <= 8 and key not in far:
                    far[key] = far[x, turn] + 1
                    queue.append(key)
        self.assertEqual(far[start, 8], far[start, -8])
        words = TRIP.split()
        self.assertEqual(far[start, 8], len(words) - 1)
        route = [tuple("SLRN".index(c) for c in w[:3]) + ("SLN".index(w[3]),) for w in words]
        self.assertEqual((route[0], route[-1]), (start, start))
        turn = 0
        for x, y in zip(route, route[1:]):
            self.assertIn(y, near[x])
            turn += (spot[demands(bars, y)[0]] - spot[demands(bars, x)[0]] + 4) % 8 - 4
        self.assertEqual(turn, 8)

    def test_two_bars_replace_a_dial(self):
        """Two bars with three places each and one post replace a dial with four positions."""
        rng = random.Random(3)
        shows = {(0, 0): 0, (1, 2): 1, (0, 2): 2, (1, 0): 3}  # (bar, place) and dial position
        line = {p: [p - 1, p + 1] for p in range(3)}
        for trial in range(30):
            n, edges = other = rng.choice([PATH, STAR, RING4, LOLLY])
            bad = {(v, w) for v in range(4) for w in range(n) if rng.random() < 0.3}
            posts = {(0, 1): {(1, 1)}, (0, 2): set(), (1, 2): set()}
            for (bar, place), v in shows.items():
                posts[bar, 2] |= {(place, w) for w in range(n) if (v, w) in bad}
            near = {v: [a + b - v for a, b in edges if v in (a, b)] for v in range(n)}
            new = space([range(3), range(3), range(n)], [line, line, near], posts)
            old = old_space(Machine([RING4, other], {(0, 1): bad}))
            (label, loops), (mark, rings) = shape(*old), shape(*new)
            pairs = {(mark[x], label[shows[bar, x[bar]], x[2]])
                     for x in new[0] for bar in (0, 1) if (bar, x[bar]) in shows}
            self.assertEqual((len(pairs), len(pairs)), (len(loops), len(rings)))
            for a, b in pairs:
                self.assertEqual(rings[a], loops[b])

    def test_random_machines(self):
        rng = random.Random(7)
        pool = [PATH, STAR, RING3, RING4, RING5, THETA, LOLLY]
        most = 0
        for trial in range(40):
            tracks = [rng.choice(pool) for _ in range(2)]
            if tracks == [RING3, RING3] and trial % 2:
                tracks[1] = RING4
            odds = rng.choice((0, 0.1, 0.2, 0.3))
            apart = {(0, 1): {p for p in product(range(tracks[0][0]), range(tracks[1][0]))
                              if rng.random() < odds}}
            closed = {0: {0}} if trial % 5 == 0 else {}
            most = max(most, self.compare(Machine(tracks, apart, closed))[1])
        self.assertGreater(most, 2)

    def test_three_parts(self):
        rng = random.Random(11)
        pool = [PATH, STAR, RING4, (2, [(0, 1)])]
        for trial in range(6):
            tracks = [rng.choice(pool) for _ in range(3)]
            apart = {(i, j): {p for p in product(range(tracks[i][0]), range(tracks[j][0]))
                              if rng.random() < 0.25} for i, j in combinations(range(3), 2)}
            self.compare(Machine(tracks, apart))

    def test_two_tokens_on_one_track(self):
        """Two tokens that never meet on a star, a ring and a theta graph."""
        for (n, edges) in (STAR, RING4, THETA):
            self.compare(Machine([(n, edges)] * 2, {(0, 1): {(v, v) for v in range(n)}}))


if __name__ == "__main__":
    unittest.main()
