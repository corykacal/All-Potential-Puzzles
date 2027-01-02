"""Exact witness, stroke and branch checks for research/universal/fewer_selectors.md."""
from collections import defaultdict
from itertools import combinations, product
import unittest

if __package__:
    from .test_four_bodies import F, det, faces, marks, scaled, sub
else:
    from test_four_bodies import F, det, faces, marks, scaled, sub


V_E, V_T, E_T = PAIRS = tuple(combinations(range(3), 2))
EXAMPLES = (
    ((0, 1, 2), (0, 2, 3)),
    ((0, 1, 2), (3, 4, 5)),
    tuple(combinations(range(4), 3)),
)


def recurrence(groups):
    """The hardware direction sequence restarts for each complex."""
    x, d = 71, 1000003
    directions = {}
    for axis, group in enumerate(groups):
        for label in group:
            point = []
            for i in range(3):
                x = (x*x+17) % d
                point.append(F(d if i == axis else x, d))
            directions[label] = tuple(point)
    assert all(det(*triple) for triple in combinations(directions.values(), 3))
    return directions


def records(groups, directions, pair):
    """Solve via all four signed minors, then verify in the original space."""
    i, j = pair
    options = list(product(groups[i], groups[j]))
    result = []
    for (v, w), (a, b) in product(options, repeat=2):
        if v < w or not a < b or v == a or w == b:
            continue
        cols = [directions[t] for t in (v, w, a, b)]
        c = [(-1)**k * det(*(cols[:k]+cols[k+1:])) for k in range(4)]
        if c[0] == c[1]:
            continue
        s, t, x, y = (abs(z/(c[0]-c[1])) for z in c)
        if c[0]*c[1] >= 0 or c[0]*c[2] >= 0 or c[0]*c[3] <= 0:
            continue
        assert min(s, t, x, y) > 0 and s+t == 1
        assert sub(scaled(cols[0], s), scaled(cols[1], t)) == sub(
            scaled(cols[2], x), scaled(cols[3], y))
        result.append((s, x/(x+y), x+y))
    return result


def families(rows):
    actual, rival = defaultdict(list), set()
    for s, r, m in rows:
        actual[s].append(m)
        rival.add(r)
    if not rival.isdisjoint(actual):
        raise ValueError("overlap between actual and rival fractions")
    return dict(actual), rival


def crossing(p, s, q, z):
    """Intersect two fraction lines by matching their common coordinate."""
    joint, = set(p) & set(q)
    weights = [None]*3
    for pair, fraction in ((p, s), (q, z)):
        u, v = fraction, 1-fraction
        denominator = u if pair[0] == joint else v
        weights[pair[0]], weights[pair[1]] = u/denominator, v/denominator
    total = sum(weights)
    return tuple(x/total for x in weights)


def project(tau, p):
    return tau[p[0]] + tau[p[1]]


def arrangement(rows):
    by_pair = {p: families(rows[p]) for p in PAIRS}
    lines = {p: set(a) | r for p, (a, r) in by_pair.items()}
    points = {}
    for p, q in combinations(PAIRS, 2):
        for s, z in product(lines[p], lines[q]):
            tau = crossing(p, s, q, z)
            assert min(tau) > 0 and sum(tau) == 1
            if tau in points:
                raise ValueError("three concurrent lines")
            points[tau] = {p: s, q: z}
    return by_pair, points


def choose_caps(rows, data, points):
    """Half of the tightest upper bound specified at each step."""
    bounds = {p: min([F(1)] + [m for _, _, m in rows[p]]) for p in PAIRS}
    caps = {V_E: bounds[V_E]/2}
    h = 2*max([F(1)]+[m for _, _, m in rows[V_E]])/caps[V_E]
    for p, level in ((V_T, h), (E_T, None)):
        if p == E_T:
            level = max(h, 1/caps[V_T])
        for tau, meeting in points.items():
            if p not in meeting:
                continue
            if p == V_T and meeting.get(V_E) not in data[V_E][0]:
                continue
            for m in data[p][0].get(meeting[p], ()):
                bound = m*project(tau, p)/level
                bounds[p] = min(bounds[p], bound)
        caps[p] = bounds[p]/2
    return caps, h


def height(meeting, data, caps, baseline):
    return max([baseline] + [1/caps[p] for p, s in meeting.items()
                            if s in data[p][1]])


class FewerSelectors(unittest.TestCase):
    def test_five(self):
        expected = ((3, F(90436, 99271), 2),
                    (6, F(1024519, 1122946), 3),
                    (16, F(10031, 11374), 8))
        for facets, result, ties in zip(EXAMPLES, expected, (1, 1, 2)):
            groups = faces(facets)
            rows = records(groups, marks(groups), V_T)
            actual, rivals = families(rows)
            critical = min(m for _, _, m in rows)
            self.assertEqual(len(actual), len(rows))
            self.assertEqual((len(rows), critical, sum(m <= 1 for _, _, m in rows)),
                             result)
            # The radial polygon uses unit stroke except on rival rays.
            knots = sorted({F(0), F(1)} | set(actual) | rivals)
            chain = {s: scaled((s, 1-s), F(1, 2) if s in rivals else F(1))
                     for s in knots}
            for lo, hi in zip(knots, knots[1:]):
                a, b = chain[lo], chain[hi]
                self.assertLess(a[0]*b[1], a[1]*b[0])
            self.assertTrue(all(m*sum(chain[s]) > sum(chain[r])
                                for s, r, m in rows))
            # Closed cap means that equality already admits a false hit.
            self.assertEqual(sum(m <= critical for _, _, m in rows), ties)

    def check_heights(self, rows, data, points, caps, baseline):
        # Test the tightest bounds independently. At least one bound per
        # pair must be attained if that cap is doubled with earlier caps fixed.
        slack = {p: [F(1)-2*caps[p]] for p in PAIRS}
        samples = defaultdict(list)
        for p in PAIRS:
            for s, r, m in rows[p]:
                self.assertLess(caps[p], m)  # actual endpoint, height 1
                slack[p].append(m-2*caps[p])
                self.assertIn(r, data[p][1])
        for tau, meeting in points.items():
            h = height(meeting, data, caps, baseline)
            passed = set()
            for p, s in meeting.items():
                t = project(tau, p)
                self.assertEqual(tau[p[0]], s*t)
                if s in data[p][1]:
                    self.assertLessEqual(t/h, caps[p])
                    continue
                samples[p, s].append((t, h))
                for m in data[p][0][s]:
                    cost = m*t/h
                    if cost <= caps[p]:
                        passed.add(p)
                    if p == V_E:
                        self.assertLess(cost, caps[p])
                    elif p == E_T:
                        self.assertGreater(cost, caps[p])
                        limit = max(baseline, 1/caps[V_T])
                        slack[p].append(m*t - 2*caps[p]*limit)
                    elif meeting.get(V_E) in data[V_E][0]:
                        self.assertEqual(h, baseline)
                        self.assertGreater(cost, caps[p])
                        slack[p].append(m*t - 2*caps[p]*baseline)
            self.assertLessEqual(len(passed), 1)
        for p in PAIRS:
            self.assertEqual(min(slack[p]), 0)

        # Along a line, interpolate the signed acceptance margin itself.
        # A unique root must occur on the specified end segment, with
        # equality accepted. The 13 pair has no common third label.
        for p in (V_E, E_T):
            for s, _, m in rows[p]:
                line = [(F(0), F(1)), *sorted(samples[p, s]), (F(1), F(1))]
                gap = [caps[p]*h-m*t for t, h in line]
                last = len(line)-2 if p == V_E else 0
                self.assertTrue(all(x > 0 for x in gap[:last+1]))
                self.assertTrue(all(x < 0 for x in gap[last+1:]))
                u, v = gap[last:last+2]
                t, h = line[last]
                z, k = line[last+1]
                fraction = u/(u-v)
                self.assertTrue(0 < fraction < 1)
                self.assertEqual(m*(t+fraction*(z-t)),
                                 caps[p]*(h+fraction*(k-h)))

    def test_four(self):
        expected = (((18, 1, 4), 376), ((63, 2, 4), 1544), ((29, 9, 29), 5452))
        total = 0
        for facets, result in zip(EXAMPLES, expected):
            groups = faces(facets)
            u = recurrence(groups)
            rows = {p: records(groups, u, p) for p in PAIRS}
            data, points = arrangement(rows)
            self.assertEqual((tuple(len(rows[p]) for p in PAIRS), len(points)),
                             result)
            caps, baseline = choose_caps(rows, data, points)
            self.check_heights(rows, data, points, caps, baseline)
            # At twice the chosen 13 cap, one crossing with an actual
            # 12 line attains equality and loses the required rejection.
            hits = [tau for tau, meet in points.items()
                    if meet.get(V_E) in data[V_E][0]
                    for m in data[V_T][0].get(meet.get(V_T), ())
                    if m*project(tau, V_T) <= baseline*2*caps[V_T]]
            self.assertEqual(len(hits), 1)
            total += len(points)
        self.assertEqual(total, 7372)

    def test_shared_fraction(self):
        groups = faces(EXAMPLES[1])
        rows = records(groups, marks(groups), V_E)
        actual, rivals, _ = map(set, zip(*rows))
        self.assertEqual(len(actual & rivals), 5)
        with self.assertRaisesRegex(ValueError, "overlap"):
            families(rows)

    def test_concurrent(self):
        rows = {p: [(F(1, 2), F(1, 3), F(1))] for p in PAIRS}
        with self.assertRaisesRegex(ValueError, "concurrent"):
            arrangement(rows)

    def test_no_records(self):
        groups = faces([[0]])
        rows = {p: records(groups, marks(groups), p) for p in PAIRS}
        data, points = arrangement(rows)
        self.assertFalse(points)
        caps, baseline = choose_caps(rows, data, points)
        self.assertEqual(set(caps.values()), {F(1, 2)})
        self.check_heights(rows, data, points, caps, baseline)


if __name__ == '__main__':
    unittest.main()
