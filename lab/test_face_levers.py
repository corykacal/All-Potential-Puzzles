"""Independent kinematic checks for the nominal cam and slotted-lever equations.

The printed stop list and the permitted triples are separate test oracles.
No solver, layout evaluator, or generated geometry is imported.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import atan2, degrees, hypot
import unittest


BLOCKED = (
    "124 126 136 145 156 234 235 246 256 346 356 456",
    "124 126 135 146 156 234 236 245 256 346 356 456",
)
ALLOWED = (
    "125 123 345 134 135 245 236 146",
    "125 123 345 134 235 145 136 246",
)


def stop_inputs(parity):
    return [tuple(int(i)-1 for i in triple+"7") for triple in BLOCKED[parity].split()]


def hidden_stops(board):
    # Read the two published prototype rows. All other L boards are just
    # relabelings of 4, 5, 6 on the identity-matching prototype.
    if board == "H":
        triples = "124 125 126 134 135 136 234 235 236 456"
    else:
        prototype = "123 124 125 134 136 156 235 236 246 345"
        triples = prototype.translate(str.maketrans("456", board))
    allowed = {frozenset(t) for t in triples.split()}
    return [tuple(int(i)-1 for i in t)+(6,) for t in combinations("123456", 3)
            if frozenset(t) not in allowed]


def cam(t):
    if t <= 0:
        return 0
    if t >= 11:
        return 8
    return 8*t*t*(33-2*t)/1331


def position(height):
    """Invert the rising ramp alone, with no choice among the flats."""
    if height == 8:
        return 11
    low, high = 0, 11
    for _ in range(55):
        mid = (low+high)/2
        if cam(mid) < height:
            low = mid
        else:
            high = mid
    return (low+high)/2


def tree(leaves, error=0):
    """Return the last pivot height of a complete binary lever tree."""
    while len(leaves) > 1:
        leaves = [(x+y)/2+error for x, y in zip(leaves[::2], leaves[1::2])]
    return leaves[0]


def clearances(q, stops):
    active = [cam(t) for t in q]
    result = [7-tree([active[i] for i in ids]) for ids in stops]
    result.append(6.5-tree([cam(24-t) for t in q]+[0]))
    return result


def registered(word):
    return [24*((word >> i) & 1) for i in range(7)]


def permitted(word, parity):
    numbers = "".join(str(i+1) for i in range(6) if word & (1 << i))
    if word & 64:
        return len(numbers) <= 2 or numbers in ALLOWED[parity].split()
    return bool(numbers)


def torus_margin(q):
    # Two tetrahedron boundaries on 1237 and 4567, joined only at 7.
    a = [cam(t) for t in q]
    blocked = [6-tree([a[i], a[j]]) for i in range(3) for j in range(3, 6)]
    blocked.extend(clearances(q, [(0, 1, 2, 6), (3, 4, 5, 6)]))
    return min(blocked)


class LeverTests(unittest.TestCase):
    def test_registered_and_full_strokes(self):
        for parity in (0, 1):
            tests = stop_inputs(parity)
            self.assertEqual(len(set(tests)), 12)
            licensed = {w for w in range(128) if permitted(w, parity)}
            legal = {w for w in range(128) if min(clearances(registered(w), tests)) >= 0}
            self.assertEqual(legal, licensed)
            self.assertEqual(len(legal), 93)
            census = Counter(sum(set(t).issubset(four) for t in ALLOWED[parity].split())
                             for four in combinations("123456", 4))
            self.assertEqual(census, {1: 8, 2: 5, 3: 2})

            graph = {w: [] for w in legal}
            for u in range(128):
                for i in range(7):
                    if u & (1 << i):
                        continue
                    v = u | (1 << i)
                    q = registered(u)
                    # Each stop uses only one polarity of the moving handle.
                    # Its global minimum clearance is at a stroke endpoint.
                    expected = min(clearances(q, tests)+clearances(registered(v), tests))
                    if u not in legal or v not in legal:
                        self.assertLess(expected, 0)
                        continue
                    self.assertGreaterEqual(expected, 0.5)
                    for step in range(1, 48):
                        q[i] = step/2
                        self.assertGreaterEqual(min(clearances(q, tests)), expected)
                    graph[u].append(v)
                    graph[v].append(u)
            self.assertEqual(sum(map(len, graph.values())), 550)

            # Walk the measured graph starting with only the gate high.
            distance, ways, todo = {64: 0}, {64: 1}, [64]
            for u in todo:
                for v in graph[u]:
                    if v not in distance:
                        todo.append(v)
                        distance[v], ways[v] = distance[u]+1, 0
                    if distance[v] == distance[u]+1:
                        ways[v] += ways[u]
            self.assertEqual(Counter(distance.values()),
                             dict(enumerate([1, 6, 21, 23, 20, 15, 6, 1])))
            self.assertEqual((distance[63], ways[63]), (7, 1728))

    def test_hidden_boards_and_four_probe_contacts(self):
        signatures = {}
        for label in ["H"] + ["".join(p) for p in permutations("456")]:
            tests = hidden_stops(label)
            self.assertEqual(len(tests), 10)
            legal = {w for w in range(128) if min(clearances(registered(w), tests)) >= 0}
            self.assertEqual(len(legal), 95)
            arcs = sum((w ^ (1 << i)) in legal for w in legal for i in range(7))
            self.assertEqual(arcs, 566)
            ways = {64: 1}
            for w in sorted(legal, key=lambda v: (v ^ 64).bit_count()):
                if w != 64:
                    ways[w] = sum(ways.get(w ^ (1 << i), 0) for i in range(7))
            self.assertEqual(ways[63], 1800)

            gaps = []
            for trial in ("156", "146", "256", "246"):
                q = registered(64)
                for i in trial[:2]:
                    q[int(i)-1] = 24
                q[int(trial[-1])-1] = 5.5
                gaps.append(min(clearances(q, tests)))
            self.assertGreaterEqual(min(gaps), 0)
            signatures[label] = tuple(g > 0 for g in gaps)
        self.assertEqual(signatures["H"], (False,)*4)
        self.assertEqual(len(set(signatures.values())), 7)

    def test_ambiguous_reports(self):
        for t in (11, 11.5, 12, 12.5, 13):
            self.assertEqual((cam(t), cam(24-t)), (8, 8))
        for parity in (0, 1):
            stops = stop_inputs(parity)
            # All heights within the plateau have the same two outputs.
            for q in product((0, 12, 24), repeat=7):
                options = [(0, 1) if t == 12 else (int(t == 24),) for t in q]
                every_corner = all(permitted(sum(x << i for i, x in enumerate(bits)), parity)
                                   for bits in product(*options))
                self.assertEqual(min(clearances(q, stops)) >= 0, every_corner, q)

    def test_contact_on_135_and_release(self):
        odd, even = stop_inputs(1), stop_inputs(0)
        index = odd.index((0, 2, 4, 6))

        def pose(five, gate):
            return [24, 0, 24, 0, five, 0, gate]

        self.assertGreater(min(clearances(pose(24, 24), even)), 0)
        for offset, sign in [(-1/64, 1), (0, 0), (1/64, -1)]:
            gap = min(clearances(pose(5.5+offset, 24), odd))
            self.assertEqual((gap > 0)-(gap < 0), sign)
        for gate in (24, 13, 12.5, 12, 11.5, 11):
            self.assertEqual(min(clearances(pose(5.5, gate), odd)), 0)

        for k in range(33):
            s = k/32
            q = pose(position(4+4*s), position(8-4*s))
            self.assertAlmostEqual(tree([cam(q[4]), cam(q[6])]), 6)
            gaps = clearances(q, odd)
            self.assertAlmostEqual(gaps.pop(index), 0)
            self.assertGreaterEqual(min(gaps), 1)
            # Move the lower of the two followers a little into the stop.
            i = 4 if s <= 0.5 else 6
            q[i] = position(cam(q[i])+1/64)
            self.assertAlmostEqual(min(clearances(q, odd)), -1/256)
        self.assertGreaterEqual(min(clearances(pose(11, 0), odd)), 0)
        self.assertGreaterEqual(min(clearances(pose(24, 0), odd)), 0)

    def test_slotted_arms_and_layer_clearance(self):
        maximum = 0
        for parity in (0, 1):
            rods = 0
            planes = []
            trees = stop_inputs(parity)+[tuple(range(8))]
            for layer, ids in enumerate(trees):
                rods += len(ids)-1
                depth = len(ids).bit_length()-1
                base = 15*layer
                planes += [base+3*j for j in range(2*depth+1)]
                # The extremal pivot heights occur at endpoint heights.
                for values in product((0, 8), repeat=len(ids)):
                    pins = [(24*i, p) for i, p in zip(ids, values)]
                    while len(pins) > 1:
                        next_pins = []
                        last_end = None
                        for (x, p), (y, r) in zip(pins[::2], pins[1::2]):
                            a = (y-x)/2
                            d = hypot(a, (r-p)/2)
                            maximum = max(maximum, d-a)
                            self.assertGreaterEqual(a, 12)
                            self.assertLess(abs(degrees(atan2(r-p, y-x))), 19)
                            self.assertTrue(a-1 < d < a+1)
                            # Extension of each lever beyond the outer pin,
                            # plus the 4 mm radius of its capsule.
                            extra_y = (a+1-d)*abs(r-p)/(2*d)
                            self.assertGreater(min(p, r)-extra_y-4, -4.32)
                            self.assertLess(max(p, r)+extra_y+4, 12.32)
                            if last_end is not None:
                                self.assertGreaterEqual(x-5-last_end, 14)
                            last_end = y+5
                            next_pins.append(((x+y)/2, (p+r)/2))
                        pins = next_pins
                    self.assertEqual(pins[0][1], sum(values)/len(values))
            self.assertEqual(rods, 43)
            self.assertEqual((planes[0], planes[-1]), (0, 198))
            self.assertTrue(all(b-a-2 >= 1 for a, b in zip(planes, planes[1:])))
            # Feed / terminal pins pass one plane, intermediate pins two.
            for reach, layers in [(4.5, 1), (7.5, 2)]:
                self.assertGreater(reach, layers*3+1)
                self.assertEqual(3*(layers+1)-1-reach, 0.5)
        self.assertAlmostEqual(maximum, 160**0.5-12)
        self.assertLess(maximum, 0.65)

    def test_cam_normal_clearance(self):
        radius, curvature = 1.25, 48/121
        self.assertLess(radius*curvature, 1)
        for rear in (False, True):
            def profile(t):
                return cam(24-t if rear else t)

            for k in range(49):
                t = k/2
                u = min(1, max(0, (24-t if rear else t)/11))
                slope = (-1 if rear else 1)*48*u*(1-u)/11
                norm = hypot(slope, 1)
                for offset in (-1.3, -radius, radius, 1.3):
                    # In the moving plate frame the centerline is (-t,F(t)).
                    z = -t+offset*slope/norm
                    y = profile(t)+offset/norm
                    for j in range(-8, 57):
                        s = j/2
                        dist2 = (z+s)**2+(y-profile(s))**2
                        bound = offset**2+(1-abs(offset)*curvature)*(s-t)**2
                        self.assertGreaterEqual(dist2+1e-11, bound)

    def test_error_limits(self):
        for leaves, stop in (([8]*4, 7), ([8]*7+[0], 6.5)):
            depth = len(leaves).bit_length()-1
            budget = 4/len(leaves)
            self.assertEqual(tree(leaves)-stop, budget)
            self.assertLess(0.10+depth*0.08+0.10, budget)
            # Equal signed errors at every pivot level and at the terminal
            # can admit an invalid input when the strict bound is exhausted.
            drift = budget/(depth+1)
            self.assertAlmostEqual(tree(leaves, -drift), stop+drift)

    def test_torus_peak(self):
        def handoff(peak):
            path = [[24, 24, 24, 0, 0, 0, 0]]
            for i, q in [(2, 0), (1, 0), (6, peak), (0, 0),
                         (3, 24), (6, 0), (4, 24), (5, 24)]:
                path.append(path[-1].copy())
                path[-1][i] = q
            # Each stroke changes just one input. Every stop is monotone on
            # that stroke, so the vertex minimum checks the entire sweep.
            cost = sum(sum(abs(x-y) for x, y in zip(a, b)) for a, b in zip(path, path[1:]))
            return min(map(torus_margin, path)), cost

        self.assertLess(handoff(18.5-1/64)[0], 0)
        self.assertEqual(handoff(18.5), (0, 181))
        self.assertGreater(handoff(18.5+1/64)[0], 0)
        self.assertEqual(handoff(24)[1], 192)
        # In a handoff with all numbered handles at or below 13, the
        # connector must supply the full four-unit deficit on its own.
        self.assertEqual(torus_margin([13, 0, 0, 0, 0, 0, 18.5]), 0)
        self.assertLess(torus_margin([13, 0, 0, 0, 0, 0, 18.5-1/64]), 0)


if __name__ == "__main__":
    unittest.main()
