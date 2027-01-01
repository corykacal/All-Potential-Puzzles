"""Measure visible bar travel on nominal contact grids and swept physical lifts."""
from heapq import heappop, heappush
from itertools import combinations, product
from math import inf
import unittest

if __package__:
    from .face_lift import compile_bank
    from .triangle_selector import geometry, lift
    from .test_face_lift import four_vertex_families
    from .test_triangle_selector import overlap, pad_solid, tip_solid
else:
    from face_lift import compile_bank
    from triangle_selector import geometry, lift
    from test_face_lift import four_vertex_families
    from test_triangle_selector import overlap, pad_solid, tip_solid


# Both contact heights and both endpoints, for visible and helper bars.
HEIGHTS = (0, 10, 14, 24)


def measured_options(board):
    """Find the legal heights of each registered tip from its mating solids."""
    layout = geometry(board)
    pads = {(p["plate"], p["bar"]): p for p in layout["pads"]}
    options = []
    for plate, row in zip(layout["selectors"], board["plates"]):
        seats = []
        for k, lit in enumerate(row):
            i = abs(lit)
            pad = pads[plate["plate"], i]
            tip = tip_solid(plate["tips"][k], [plate["translation_hull"][k]])
            clear = {q for q in HEIGHTS if overlap(tip, pad_solid(pad, [q])) <= 0}
            seats.append((i-1, clear))
        options.append(seats)
    return options


def motion_graph(board):
    """Keep every helper position. A move slides one bar between neighbors."""
    n = board["visible"]
    options = measured_options(board)
    graph = {}
    endpoints = {}
    for q in product(HEIGHTS, repeat=board["bars"]):
        if not all(any(q[i] in clear for i, clear in row) for row in options):
            continue
        graph[q] = []
        if all(v in (0, 24) for v in q[:n]):
            word = sum((v//24) << i for i, v in enumerate(q[:n]))
            endpoints.setdefault(word, []).append(q)
        # A single changed bar occurs at most once per plate. Two feasible
        # ends thus have a common clear corner, valid over the whole step.
        for i, v in enumerate(q):
            if not v:
                continue
            lower = HEIGHTS[HEIGHTS.index(v)-1]
            prev = q[:i]+(lower,)+q[i+1:]
            if prev in graph:
                graph[prev].append((q, i, v-lower))
                graph[q].append((prev, i, v-lower))
    return graph, endpoints


def distances(graph, start, weights):
    best = {start: 0}
    queue = [(0, start)]
    while queue:
        cost, q = heappop(queue)
        if best[q] != cost:
            continue
        for new, i, travel in graph[q]:
            candidate = cost + (travel*weights[i] if i < len(weights) else 0)
            if candidate < best.get(new, inf):
                best[new] = candidate
                heappush(queue, (candidate, new))
    return best


def graph_steps(faces, start):
    """Pair distances from a set of vertices, using the original faces alone."""
    vertices = [s for s in faces if s.bit_count() == 1]
    queue = [s for s in vertices if s & start]
    steps = dict.fromkeys(queue, 0)
    for s in queue:
        for t in vertices:
            if t not in steps and s | t in faces:
                steps[t] = steps[s]+1
                queue.append(t)
    return steps


def physical_cost(data, heights):
    """Replay the compiler's straight strokes with different peak heights.

    The triangular selector audit covers all unrelated body pairs over
    their full movement ranges. Here each mating pair is swept, including
    every hidden selector and helper, allowing tangency but no penetration.
    """
    board = compile_bank(data)
    layout = geometry(board)
    plan = lift(board)
    pads = {(p["plate"], p["bar"]): p for p in layout["pads"]}
    positions = list(plan["initial_xy"])
    q = [24*((plan["first"] >> i) & 1) for i in range(board["bars"])]
    cost = 0
    for step in plan["moves"]:
        before = q.copy()
        old = positions.copy()
        if "plate" in step:
            positions[step["plate"]-1] = step["xy"]
        else:
            i = step["bar"]-1
            q[i] = heights.get(i+1, 24) if step["height"] else 0
            if i < board["visible"]:
                cost += abs(q[i]-before[i])
        for j, plate in enumerate(layout["selectors"]):
            for tip, lit in zip(plate["tips"], board["plates"][j]):
                i = abs(lit)-1
                a = tip_solid(tip, [old[j], positions[j]])
                b = pad_solid(pads[j+1, i+1], [before[i], q[i]])
                if overlap(a, b) > 0:
                    return inf
    return cost


class FaceLengthTests(unittest.TestCase):
    def test_all_four_vertex_complexes(self):
        total = 0
        for faces, bad in four_vertex_families():
            total += 1
            board = compile_bank({"vertices": 4, "forbidden": bad})
            graph, endpoints = motion_graph(board)
            self.assertEqual(set(endpoints), faces)
            for a, starts in endpoints.items():
                steps = graph_steps(faces, a)
                # Fix one full initial pose. Check *every* possible sampled
                # helper assignment at the destination, including a itself.
                best = distances(graph, starts[0], [1]*4)
                for b, finishes in endpoints.items():
                    delta = min((d for s, d in steps.items() if s & b), default=inf)
                    value = 24*(a ^ b).bit_count()+28*max(0, delta-1)
                    self.assertEqual({best.get(q, inf) for q in finishes}, {value},
                                     (bad, a, b, delta))
        self.assertEqual(total, 114)

    def test_weighted_route_switch_and_peak_heights(self):
        # Two edges through 2, three through 3 and 4. No direct exit.
        bank = compile_bank({"vertices": 5, "edges": [[1, 2], [2, 5], [1, 3], [3, 4], [4, 5]]})
        graph, endpoints = motion_graph(bank)
        for price, optimum, peaks in ((1, 76, (14, 0, 0)), (2, 104, (14, 14, 14)),
                                      (3, 104, (0, 14, 14))):
            weights = [1, price, 1, 1, 1]
            start, goal = endpoints[1][0], endpoints[16][0]
            left = distances(graph, start, weights)
            right = distances(graph, goal, weights)
            self.assertEqual(left[goal], optimum)
            on_shortest = [q for q in left if left[q]+right.get(q, inf) == optimum]
            self.assertEqual(tuple(max(q[i] for q in on_shortest) for i in (1, 2, 3)), peaks)
            # At the tie both alternatives are optimal, but no optimum
            # activates the short branch and the long branch together.
            self.assertFalse(any(q[1] and (q[2] or q[3]) for q in on_shortest))

    def test_tangent_handoff_and_fixed_endpoint_heights(self):
        # Two tetrahedron boundaries sharing only bar 7. Both the positive
        # witness and the negative four-bar clauses use split chains.
        data = {"vertices": 7,
                "forbidden": [[a, b] for a in (1, 2, 3) for b in (4, 5, 6)]
                             + [[1, 2, 3, 7], [4, 5, 6, 7]],
                "route": [[1, 2, 3], [1, 2], [1], [1, 7], [7], [4, 7],
                          [4], [4, 5], [4, 5, 6]]}
        self.assertEqual(physical_cost(data, {7: 14-1/64}), inf)
        self.assertEqual(physical_cost(data, {7: 14}), 172)
        self.assertEqual(physical_cost(data, {7: 14+1/64}), 172+1/32)
        self.assertEqual(physical_cost(data, {}), 192)

    def test_thresholds_at_both_signs_and_every_corner(self):
        data = {"vertices": 5, "forbidden": [[1, 2, 3, 4, 5]]}
        board = compile_bank(data)
        layout = geometry(board)
        pads = {(p["plate"], p["bar"]): p for p in layout["pads"]}
        seen = set()
        for p, row in zip(layout["selectors"], board["plates"]):
            for k, lit in enumerate(row):
                seen.add((k, lit > 0))
                pad = pads[p["plate"], abs(lit)]
                tip = p["tips"][k]
                for j, xy in enumerate(p["translation_hull"]):
                    solid = tip_solid(tip, [xy])
                    if k != j:
                        self.assertLess(overlap(solid, pad_solid(pad, [0, 24])), 0)
                        continue
                    for truth, result in ((14-1/64, 1), (14, 0), (14+1/64, -1)):
                        q = truth if lit > 0 else 24-truth
                        self.assertEqual(overlap(solid, pad_solid(pad, [q])), result)
        self.assertEqual(seen, set(product(range(3), (False, True))))


if __name__ == "__main__":
    unittest.main()
