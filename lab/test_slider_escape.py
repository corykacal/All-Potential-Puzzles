"""Independent finite checks of the paid slider cutoff and the parallel extension.

All coordinates are integers in sixteenths. Piecewise straight grid edges
either change one label at fixed progress or move along one radial segment.
The full timed-path arguments are in research/departure/slider_escape.md.
"""
from collections import defaultdict
from heapq import heappop, heappush
from itertools import product
import unittest


U = 16
HALF = U // 2


def distance(a, b):
    return sum(abs(x-y) for x, y in zip(a, b))


def pose(q, h, branch):
    """Two-point cone. Apex reading 0, two base vertices at reading 1."""
    w = 2*min(q, U-q)
    p = min(U, 2*(U-q))
    assert p*h % U == w*h % U == 0
    reading = p*h // U
    high = w*h // U
    return (0, q, reading, p-reading, w-high, high*(1-branch), high*branch)


def grid():
    start = (U, 0, U, 0, 0, 0, 0)
    graph = defaultdict(dict)

    def join(u, v):
        if u != v:
            graph[u][v] = graph[v][u] = distance(u, v)

    join(start, pose(0, U, 0))
    for branch in (0, 1):
        for q in range(0, U+1, 2):
            for h in range(0, U+1, 4):
                u = pose(q, h, branch)
                if q:
                    join(u, pose(q-2, h, branch))
                if h:
                    join(u, pose(q, h-4, branch))
    return graph, start, pose(U, 0, 0)


def search(graph, start):
    """Shortest prices indexed by pose, clipped peak and largest drawdown."""
    first = start, min(start[1], HALF), 0
    price = {first: 0}
    queue = [(0, first)]
    while queue:
        paid, state = heappop(queue)
        if paid != price[state]:
            continue
        u, peak, drop = state
        for v, cost in graph[u].items():
            q = min(v[1], HALF)
            target = v, max(peak, q), max(drop, peak-q)
            if target not in price or paid+cost < price[target]:
                price[target] = paid+cost
                heappush(queue, (paid+cost, target))
    return price


class Escape(unittest.TestCase):
    def test_drop_prices(self):
        graph, start, end = grid()
        price = search(graph, start)
        arrivals = {drop: paid for (v, _, drop), paid in price.items() if v == end}
        self.assertEqual(arrivals, {d: 5*U+6*d for d in range(0, HALF+1, 2)})

    def test_radial_completion(self):
        graph, start, end = grid()
        remaining = {}
        for (v, _, _), paid in search(graph, end).items():
            remaining[v] = min(remaining.get(v, paid), paid)
        for v in graph:
            if v == start:
                continue
            q = v[1]
            self.assertEqual(remaining[v], 4*U-3*q if q <= HALF else 5*(U-q))

    def test_parallel_turns(self):
        # Full crossings can use either lane in either direction.
        # Check attained costs and multiplicities at the first appearance.
        best, count = {}, defaultdict(int)
        for length in range(1, 10, 2):
            for lanes in product((-1, 1), repeat=length):
                winding = 0
                paid = U
                for i, lane in enumerate(lanes):
                    direction = 1 if i % 2 == 0 else -1
                    winding += direction*lane
                    # Coordinates of the two parallel lanes with common
                    # progress, slider and terminal, restricted to h = p.
                    def radial(q):
                        _, q, h, k, _, a, b = pose(q, U, 0 if lane == 1 else 1)
                        return q, h, k, a, b
                    paid += (distance(radial(0), radial(HALF))
                             + distance(radial(HALF), radial(U)))
                if winding not in best or paid < best[winding]:
                    best[winding], count[winding] = paid, 1
                elif paid == best[winding]:
                    count[winding] += 1
        self.assertEqual(best, {i: U*(1+4*abs(i)) for i in range(-9, 10, 2)})
        self.assertTrue(all(count[i] == 1 for i in best))

    def test_three_lane_births(self):
        # Free reductions of all lane strings, including backtracking.
        first = {}
        for n in range(1, 10, 2):
            for raw in product('ABC', repeat=n):
                path = []
                for lane in raw:
                    if path and lane == path[-1]:
                        path.pop()
                    else:
                        path.append(lane)
                first.setdefault(tuple(path), n)
        births = defaultdict(int)
        for word, n in first.items():
            self.assertEqual(n, len(word))
            births[1+4*n] += 1
        self.assertEqual(dict(births), {5+8*j: 3*4**j for j in range(5)})


if __name__ == "__main__":
    unittest.main()
