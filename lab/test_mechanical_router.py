"""Reconstruct the channel router and audit its undirected edge graph and slots.

Run from the project root with py -3 -B -m unittest lab.test_mechanical_router.
Geometry units are lattice pitches for the graph, integer ticks for solid tests.
"""

from collections import defaultdict, deque
from heapq import heappop, heappush
from itertools import product
import unittest


def digits(index, width):
    """Signed displacements with the most significant bit first."""
    return [(1 if index & (1 << j) else -1) * (1 << j)
            for j in reversed(range(width))]


def arm(label, register, d, h, copies=0, ordinal=0, ports=False):
    """One incidence, returned as consecutive lattice vertices."""
    row = [(1, a) for a in digits(label, d)]
    depth = [(2, a << copies) for a in digits(register, h)]
    extra = [(2, a) for a in digits(ordinal, copies)]
    depth.extend(extra + [(2, -a) for _, a in reversed(extra)])
    p = [0, sum(v for _, v in row) if ports else 0, 0]
    points = [tuple(p)]

    def step(axis, signed):
        for _ in range(abs(signed)):
            p[axis] += 1 if signed > 0 else -1
            points.append(tuple(p))

    stages = ([] if ports else row) + depth + [(1, -a) for _, a in reversed(row)]
    for axis, signed in stages:
        for value in (1, signed, -1):
            step(0, 1)
            step(axis, value)
    step(0, 1)
    return tuple(points)


def router(inputs, outputs):
    """Lists of nonempty integer port sets, one set per live register."""
    if not inputs or len(inputs) != len(outputs):
        raise ValueError("Need matching input and output banks")
    ports = tuple(inputs) + tuple(outputs)
    if any(not group or min(group) < 0 for group in ports):
        raise ValueError("Prune empty rectangles and use zero-based labels")
    d = max(map(max, ports)).bit_length()
    h = (len(inputs) - 1).bit_length()
    length = 3 * (2 * d + h) + 1
    graph = defaultdict(set)
    left, right = {}, {}
    for r, (inc, out) in enumerate(zip(inputs, outputs)):
        for i in inc:
            left[i, r] = arm(i, r, d, h)
        for j in out:
            other = arm(j, (1 << h) - 1 - r, d, h)
            right[r, j] = tuple((2 * length - x, -y, -z)
                                for x, y, z in reversed(other))
    for trace in (*left.values(), *right.values()):
        for a, b in zip(trace, trace[1:]):
            graph[a].add(b)
            graph[b].add(a)
    return graph, left, right, d, h


def geodesics(graph, start, end):
    """Reconstruct every optimum from the unlabelled union, ignoring directions."""
    distance = {start: 0}
    queue = deque([start])
    while queue:
        p = queue.popleft()
        for q in graph[p]:
            if q not in distance:
                queue.append(q)
                distance[q] = distance[p] + 1
    if len(distance) != len(graph):
        raise AssertionError("Unreachable channel component")
    todo = [(end,)]
    paths = set()
    while todo:
        path = todo.pop()
        if path[0] == start:
            paths.add(path)
        else:
            for q in graph[path[0]]:
                if distance[q] == distance[path[0]] - 1:
                    todo.append((q,) + path)
    return paths


def clearance_optimum(graph, start, end, pitch, slack):
    """Search all signed histories with Dijkstra, including backtracking."""
    init = (start, (0, 0, 0))
    best, count = {init: 0}, {init: 1}
    heap = [(0, init)]
    while heap:
        cost, v = heappop(heap)
        if cost != best[v]:
            continue
        p, last = v
        for q in graph[p]:
            axis, = (j for j in range(3) if p[j] != q[j])
            sign = q[axis] - p[axis]
            target = q, last[:axis] + (sign,) + last[axis + 1:]
            alt = cost + pitch - (2 * slack if last[axis] == -sign else 0)
            if target not in best or alt < best[target]:
                best[target], count[target] = alt, count[v]
                heappush(heap, (alt, target))
            elif alt == best[target]:
                count[target] += count[v]
    minimum = min(d for (p, _), d in best.items() if p == end)
    ways = sum(count[w] for w, d in best.items() if w[0] == end and d == minimum)
    return minimum, ways


def elementary_box(a, b, radius, closed):
    return product(*(range(min(lo, hi) - radius, max(lo, hi) + radius + int(closed))
                     for lo, hi in zip(a, b)))


class RouterTests(unittest.TestCase):
    def check_bank(self, inputs, outputs):
        graph, left, right, d, h = router(inputs, outputs)
        length = 3 * (2 * d + h) + 1
        ticks = length + 2 * ((1 << d) - 1 + 2*d) + (1 << h) - 1 + 2*h
        turns = max(0, 4*d-1) + max(0, 2*h-1)
        start, end = (0, 0, 0), (2 * length, 0, 0)
        expected = set()
        visible = defaultdict(set)
        for (i, r), incoming in left.items():
            self.assertEqual(len(incoming), ticks + 1)
            self.assertEqual(incoming[-1], (length, 0, 2*r - (1 << h) + 1))
            self.assertEqual(geodesics(graph, start, incoming[-1]),
                             {left[k, r] for k in inputs[r]})
            visible["in", i].add(tuple(p[:2] for p in incoming))
            for j in outputs[r]:
                outgoing = right[r, j]
                self.assertEqual(incoming[-1], outgoing[0])
                visible["out", j].add(tuple(p[:2] for p in outgoing))
                expected.add(incoming + outgoing[1:])
        self.assertTrue(all(len(projections) == 1 for projections in visible.values()))
        self.assertEqual(len(expected), sum(len(a)*len(b) for a, b in zip(inputs, outputs)))
        self.assertEqual(geodesics(graph, start, end), expected)
        self.assertLessEqual(max(len(adj) for adj in graph.values()), 3)
        for u in graph:
            for v in graph[u]:
                self.assertEqual(sum(abs(a-b) for a, b in zip(u, v)), 1)
        for pitch, slack in ((32, 1), (61, 10)):
            self.assertEqual(clearance_optimum(graph, start, end, pitch, slack),
                             (2*(ticks*pitch-2*slack*turns), len(expected)))

    def test_every_two_by_two_bank_with_two_live_registers(self):
        groups = ({0}, {1}, {0, 1})
        for p, q, r, s in product(groups, repeat=4):
            self.check_bank((p, q), (r, s))

    def test_repeated_and_non_power_of_two_ports(self):
        self.check_bank(({0},), ({0},))
        self.check_bank(({0}, {0}, {0}), ({0}, {0}, {0}))
        self.check_bank(({0, 1, 2},), ({0, 1},))
        self.check_bank(({0, 1}, {1, 2}, {0, 2}), ({0, 1}, {0, 2}, {1, 2}))
        self.check_bank(tuple({s-1 for s in range(1, 8) if s & (1 << i)}
                              for i in range(3)), ({0}, {1}, {2}))

    def test_integer_dock_product(self):
        a = ((2, 0), (1, 1), (0, 3))
        b = ((1, 2, 0), (0, 1, 2))
        graph = defaultdict(set)
        for right in (False, True):
            for r, label in product(range(2), range(3)):
                copies = b[r][label] if right else a[label][r]
                for ordinal in range(copies):
                    path = arm(label, int(right) ^ r, 2, 1, 2, ordinal, ports=True)
                    self.assertEqual(len(path), 50)
                    if right:
                        path = tuple((44-x, -y, -z) for x, y, z in path)
                    self.assertEqual(path[-1], (22, 0, 8*r-4))
                    for u, v in zip(path, path[1:]):
                        graph[u].add(v)
                        graph[v].add(u)
        for i, j in product(range(3), repeat=2):
            start, end = (0, 2*i-3, 0), (44, 3-2*j, 0)
            expected = sum(a[i][r]*b[r][j] for r in range(2))
            paths = geodesics(graph, start, end)
            self.assertEqual(sum(len(p) == 99 for p in paths), expected)
            for pitch, delta in ((32, 1), (61, 10)):
                distance, count = clearance_optimum(graph, start, end, pitch, delta)
                cap = 2*(49*pitch - 24*delta)
                if expected:
                    self.assertEqual((distance, count), (cap, expected))
                else:
                    self.assertGreater(distance, cap)

    def test_synchronized_clearance_lifts(self):
        # Compress unit edges into straight runs. At a turn use the endpoint
        # offset prescribed in the note, then interpolate every physical tick.
        pitch, slack = 32, 1
        for d, h, k, expected in ((1, 1, 0, 600), (2, 2, 2, 2364)):
            projections = set()
            for r, copy in product(range(1 << h), range(1 << k)):
                trace = arm(0, r, d, h, k, copy)
                runs = []
                for a, b in zip(trace, trace[1:]):
                    axis, = (i for i in range(3) if a[i] != b[i])
                    if runs and runs[-1][0] == axis:
                        runs[-1] = (axis, b)
                    else:
                        runs.append((axis, b))
                counts = [0, 0, 0]
                total = [sum(i == index for i, _ in runs) for index in range(3)]
                current = [0, 0, 0]
                screen = [(0, 0)]
                edges = set(zip(trace, trace[1:]))
                for index, vertex in runs:
                    counts[index] += 1
                    target = vertex[index] * pitch
                    if index and counts[index] < total[index]:
                        target += slack if counts[index] % 3 == 0 else -slack
                    while current[index] != target:
                        current[index] += 1 if current[index] < target else -1
                        screen.append(tuple(current[:2]))
                        # There is at most one off-slab coordinate.
                        cell = [(v+slack)//pitch for v in current]
                        bands = [j for j, v in enumerate(current)
                                 if v - pitch*cell[j] > slack]
                        if bands:
                            self.assertEqual(bands, [index])
                            later = cell[:]
                            later[index] += 1
                            self.assertTrue((tuple(cell), tuple(later)) in edges or
                                            (tuple(later), tuple(cell)) in edges)
                        else:
                            self.assertIn(tuple(cell), trace)
                self.assertEqual(current, [pitch*v for v in trace[-1]])
                self.assertEqual(len(screen)-1, expected)
                projections.add(tuple(screen))
            self.assertEqual(len(projections), 1)

    def test_solid_erosion_and_access_slot(self):
        # The projected square surrounds an island. Its south edge is crossed
        # at another depth without a channel junction there.
        edges = (((0, 0, 0), (30, 0, 0)), ((0, 0, 0), (0, 15, 0)),
                 ((30, 0, 0), (30, 15, 0)), ((0, 15, 0), (30, 15, 0)),
                 ((15, -15, 15), (15, 15, 15)), ((15, 15, 0), (15, 15, 15)))
        runner = tuple(product(range(-3, 3), repeat=3))
        for slack in (0, 1):
            tunnel, wanted, slot = set(), set(), set()
            for a, b in edges:
                tunnel.update(elementary_box(a, b, 3 + slack, False))
                wanted.update(elementary_box(a, b, slack, True))
                for x, y in elementary_box(a[:2], b[:2], 2, False):
                    slot.update((x, y, z) for z in range(-5, 24))
            free = tunnel | slot
            attained = {(x, y, z) for x, y, z in product(range(-4, 35), range(-19, 20),
                                                         range(-4, 20))
                        if all((x+i, y+j, z+k) in free for i, j, k in runner)}
            self.assertEqual(attained, wanted)
            self.assertIn((15, 0, 0), attained)
            self.assertNotIn((15, 0, 7), attained)
            self.assertIn((15, 0, 15), attained)
            # If the access half-width equals the runner half-width, a shaft
            # opening itself becomes a vertical bypass at the projected crossing.
            wide = {(15+i, j, k) for i, j, k in product(range(-3, 3), range(-3, 3),
                                                         range(-3, 18))}
            self.assertTrue(all((15+i, j, z+k) in wide for i, j, k in runner
                                for z in range(16)))


if __name__ == "__main__":
    unittest.main()
