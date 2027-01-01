"""Three Empty Seats. Run with -B, optionally --full for all rail orders."""

from collections import Counter, deque
from itertools import product
import sys
import unittest

if __package__:
    from .test_face_twin_census import masks, twins
else:
    from test_face_twin_census import masks, twins


FRONT = "124 125 126 134 135 136 234 235 236 456".split()
BACK = ["".join(c for c in "123456" if c not in t) for t in FRONT]
SUPPLY = Counter("111111222222333333444455556666")
RAIL = (0, 1, 9, 5, 3, 4, 8, 2, 6, 7)
START = "356 125 123 245 134 135 236 126 234 146"
FINISH = "124 125 123 136 134 246 236 345 156 235"
OTHER = (0, 9, 4, 5, 3, 7, 1, 8, 6, 2)
MOVES = """
x5 x6 x7 -7 x4 +4 x7 +5 x8 -6 x9 -7 x10 +8 +9 +10
x5 x6 x7 +7 x4 +6 x3 +5 x2 -4 x1 +1 x4 -2 x5 -3 x6 +4 x7 -5
x8 +6 x9 -9 x6 -8 x5 +5 x8 +8 x5 -7 x4 -4 x7 +5 +6 +7
x2 x3 x4 +2 x5 -3 x6 +4 x7 -5 x8 -6 x9 -7 x10 -10
x7 +9 x6 +6 x9 +7 x10 +10 x7 +9 x6 -8 x5 +5 x8 -6 x9 +7 -8 -9
"""


def encode(order, faces):
    """Low ten bits select backs, high ten select vacant seats by tile ID."""
    state = 0
    for i, f in zip(order, faces, strict=True):
        if not f:
            state |= 1024 << i
        elif f == BACK[i]:
            state |= 1 << i
        elif f != FRONT[i]:
            raise ValueError((i, f))
    return state


def graph(width):
    """All legal counter assignments. Spatial restrictions come later."""
    edges = {}
    for raw in product(range(3), repeat=10):
        if raw.count(2) > width:
            continue
        faces = [(FRONT[i], BACK[i], "")[a] for i, a in enumerate(raw)]
        if Counter("".join(faces)) <= SUPPLY:
            edges[encode(range(10), faces)] = []
    for s in edges:
        gap = s >> 10
        if gap.bit_count() < width:
            for i in range(10):
                if not gap & (1 << i):
                    t = (s & ~(1 << i)) | (1024 << i)
                    edges[s].append(t)
                    edges[t].append(s)
    return edges


def intervals(order, width):
    ok = bytearray(1024)
    ok[0] = 1
    for i in range(10):
        gap = 0
        for j in order[i:i+width]:
            gap |= 1 << j
            ok[gap] = 1
    return ok


def search(edges, ok, start):
    queue = [start]
    dist = {start: 0}
    ways = {start: 1}
    for s in queue:
        d = dist[s] + 1
        for t in edges[s]:
            if ok[t >> 10]:
                if t not in dist:
                    dist[t] = d
                    ways[t] = ways[s]
                    queue.append(t)
                elif dist[t] == d:
                    ways[t] += ways[s]
    return dist, ways


def minimum_events(edges, ok, start, goal, counts):
    """0-1 BFS charges just one event type, allowing unbounded detours."""
    queue = deque([(start, 0)])
    dist = {start: 0}
    while queue:
        s, d = queue.popleft()
        if s == goal:
            return d
        if d != dist[s]:
            continue
        for t in edges[s]:
            if not ok[t >> 10]:
                continue
            cost = int(counts(s, t))
            if t not in dist or d + cost < dist[t]:
                dist[t] = d + cost
                if cost:
                    queue.append((t, d+1))
                else:
                    queue.appendleft((t, d))
    raise ValueError("Unreachable target")


def orders(prefix=(), rows=0, cols=0):
    """Fix first appearances of A-pairs and B labels. Put 456 on the left."""
    if len(prefix) == 10:
        yield prefix
        return
    for j in range(10):
        if j in prefix:
            continue
        if j == 9:
            if len(prefix) < 5:
                yield from orders(prefix + (j,), rows, cols)
        else:
            a, b = divmod(j, 3)
            if a <= rows and b <= cols:
                yield from orders(prefix + (j,), max(rows, a+1), max(cols, b+1))


def census(edges):
    """Score each reachable unordered pair by the number of changed faces."""
    solved = sorted(s for s in edges if s < 1024)
    farthest, reach = Counter(), Counter()
    best, records = {}, {}
    for order in orders():
        ok = intervals(order, 3)
        limit = pairs = 0
        for i, s in enumerate(solved[:-1]):
            dist, ways = search(edges, ok, s)
            for t in solved[i+1:]:
                if t not in dist:
                    continue
                pairs += 1
                d = dist[t]
                limit = max(limit, d)
                category = "H" if not s else (s ^ t).bit_count()
                if d > best.get(category, -1):
                    best[category] = d
                    records[category] = []
                if d == best[category]:
                    records[category].append((order, s, t, ways[t]))
        farthest[limit] += 1
        reach[pairs] += 1
    return farthest, reach, best, records


class RailTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.edges = graph(3)
        cls.start = encode(RAIL, START.split())
        cls.goal = encode(RAIL, FINISH.split())

    def test_incidence(self):
        boards = set()
        for s in self.edges:
            if s < 1024:
                faces = [(BACK if s >> i & 1 else FRONT)[i] for i in range(10)]
                self.assertEqual(Counter("".join(faces)), SUPPLY)
                boards.add(masks(" ".join(faces)))
        self.assertEqual(boards, set(twins()))

    def test_solution_without_graph(self):
        seats = START.split()
        self.assertEqual(len(MOVES.split()), 90)
        for token in MOVES.split():
            i = int(token[1:]) - 1
            self.assertEqual(bool(seats[i]), token[0] == "x")
            seats[i] = {"x": "", "+": FRONT[RAIL[i]], "-": BACK[RAIL[i]]}[token[0]]
            gap = [n for n, f in enumerate(seats) if not f]
            self.assertLessEqual(len(gap), 3)
            if gap:
                self.assertEqual(len(gap), gap[-1] - gap[0] + 1)
            self.assertTrue(Counter("".join(seats)) <= SUPPLY)
        self.assertEqual(seats, FINISH.split())

    def test_window(self):
        wider = graph(4)
        for width, total, distance, count in [(2, 20, None, None), (3, 441, 90, 25600),
                                               (4, 1006, 20, 768)]:
            edges = self.edges if width <= 3 else wider
            d, w = search(edges, intervals(RAIL, width), self.start)
            self.assertEqual((len(d), d.get(self.goal), w.get(self.goal)),
                             (total, distance, count))
        d, w = search(self.edges, [True]*1024, self.start)
        self.assertEqual((len(d), d[self.goal], w[self.goal]), (6959, 12, 34128))
        d, w = search(self.edges, intervals(OTHER, 3), 0)
        self.assertEqual((len(d), d[596], w[596]), (444, 84, 2560))
        self.assertEqual(search(wider, intervals(OTHER, 4), 0)[0][596], 22)

    def test_unavoidable_work(self):
        args = (self.edges, intervals(RAIL, 3), self.start, self.goal)
        pulls, opposite = [], []
        for i in RAIL:
            bit = 1 << i
            hole = bit << 10
            pulls.append(minimum_events(*args, lambda s, t: bool(~s & t & hole)))
            opposite.append(minimum_events(
                *args, lambda s, t: bool(s & ~t & hole) and bool((t ^ self.start) & bit)))
        self.assertEqual(pulls, [1, 2, 2, 5, 7, 7, 8, 5, 5, 3])
        self.assertEqual(opposite, [1, 1, 0, 3, 2, 3, 4, 3, 2, 2])
        self.assertEqual(2 * sum(pulls), len(MOVES.split()))

    def test_census(self):
        self.assertEqual(sum(1 for _ in orders()), 50400)
        if not FULL:
            return
        maxima, reach, best, records = census(self.edges)
        self.assertEqual(sum(maxima.values()), 50400)
        self.assertEqual((reach[0], reach[21]), (7, 2779))
        self.assertEqual(best, {"H": 84, 4: 82, 6: 90})
        self.assertEqual(len(records["H"]), 3)
        self.assertEqual(records[6], [(RAIL, self.goal, self.start, 25600)])


FULL = False
if __name__ == "__main__":
    if "--full" in sys.argv:
        sys.argv.remove("--full")
        FULL = True
    unittest.main()
