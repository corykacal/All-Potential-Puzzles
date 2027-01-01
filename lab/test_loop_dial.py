"""Check the marked presentations and the actual integer rows independently."""
from itertools import combinations
from math import gcd
import unittest

if __package__:
    from .loop_dial import compile_dial
else:
    from loop_dial import compile_dial


def decode(panel):
    """Use the star spanning tree. Eliminate each remaining generator once."""
    _, a, b, _ = panel.marked
    key = tuple(sorted((a, b)))
    powers = {(0, i): 0 for i in range(1, panel.n)}
    powers[key] = 1 if a < b else -1
    pending = set(panel.triangles)
    while pending:
        done = set()
        for t in pending:
            i, j, k = t
            signs = {(i, j): 1, (j, k): 1, (i, k): -1}
            missing = signs.keys() - powers.keys()
            if not missing:
                raise AssertionError("Unexpected relation among the permanent faces")
            if len(missing) == 1:
                x, = missing
                powers[x] = -signs[x] * sum(s*powers.get(e, 0) for e, s in signs.items())
                done.add(t)
        if not done:
            raise AssertionError("A generator could not be eliminated")
        pending -= done
    if powers.keys() != panel.edges:
        raise AssertionError("Incorrect 1-skeleton")
    return tuple(abs(powers[t[1:]]) for t in panel.gates)


class LoopDial(unittest.TestCase):
    def verify(self, values, interval, count):
        p = compile_dial(values, interval).trimmed()
        self.assertEqual((p.n, len(p.fixed)), count)
        self.assertEqual(decode(p), tuple(values))
        self.assertEqual(p.fixed[0], ((1,)*p.n, 3))

        def accepts(face, rows):
            return all(sum(w[j] for j in face) <= b for w, b in rows)

        for i in range(p.n):
            self.assertTrue(accepts((i,), p.fixed))
        edges = {e for e in combinations(range(p.n), 2) if accepts(e, p.fixed)}
        triangles = {t for t in combinations(range(p.n), 3) if accepts(t, p.fixed)}
        self.assertEqual(edges, p.edges)
        self.assertEqual(triangles, p.triangles | set(p.gates))
        self.assertEqual(len(triangles), len(p.triangles)+len(values))
        for start in range(len(values)+1 if interval else 1):
            for stop in range(len(values)+1):
                rows = p.rows(stop, start)[len(p.fixed):]
                current = {t for t in triangles if accepts(t, rows)}
                self.assertTrue(all(accepts(e, rows) for e in edges))
                self.assertEqual(current, p.triangles | set(p.gates[start:stop]))
                d = gcd(*(x for x, t in zip(decode(p), p.gates) if t in current))
                self.assertEqual(d, gcd(*values[start:stop]))
                # Euler characteristic determines beta_2 now that pi_1 is cyclic.
                chi = p.n - len(edges) + len(current)
                self.assertEqual(chi - 1 + int(d == 0), max(0, stop-start-1))

    def test_chain(self):
        self.verify([60, 30, 15, 5, 1], False, (25, 57))

    def test_sphere_returns(self):
        values = decode(compile_dial([60, 30, 15, 5, 1]))
        d = values[0]
        z = [-1, 1] + [0]*(d-2)
        for q, e in enumerate(values, 1):
            # The old circle folds to the new one. Count full boundaries
            # of lifted copies of the first disk with signed multiplicity.
            z = [sum(z[i::e]) for i in range(e)]
            boundary = [0]*e
            for i, signed in enumerate(z):
                for j in range(values[0]):
                    boundary[(i+j) % e] += signed
            self.assertFalse(any(boundary))
            self.assertEqual(next(j for j in range(1, e+1) if z[j:]+z[:j] == z), e)
            # Rebuild all covering boundary columns by following each walk.
            columns = []
            for m in values[:q]:
                for start in range(e):
                    walked = [0]*e
                    for j in range(m):
                        walked[(start+j) % e] += 1
                    columns.append(walked)
            self.assertTrue(all(min(col) == max(col) > 0 for col in columns))
            self.assertEqual(len(columns) - 1, q*e - 1)

    def test_optimal_margin(self):
        for r in range(1, 18):
            p = compile_dial(range(1, r+1), True)
            for weights, expected in ((p.forward, range(r)), (p.reverse, reversed(range(r)))):
                self.assertEqual(max(weights), r)
                cost = lambda t: sum(weights[j] for j in t)
                self.assertLessEqual(max(map(cost, p.triangles | p.edges)), 2*r)
                self.assertEqual(list(map(cost, p.gates)), [2*r+1+j for j in expected])

    def test_interval(self):
        self.verify([3, 4, 5, 7], True, (26, 47))

    def test_special(self):
        for values in ([1], [2], [19, 5, 19, 1, 1, 1], [2, 6, 4, 8, 6], range(1, 25)):
            self.assertEqual(decode(compile_dial(values, True)), tuple(values))
        chain = [2**i for i in range(32, -1, -1)]
        self.assertEqual(decode(compile_dial(chain)), tuple(chain))

    def test_invalid(self):
        for values in ([], [4, 3], [7, 14], [1, 1], [0], [1.5], [True]):
            with self.assertRaises(ValueError):
                compile_dial(values)
        for args in ((1, 1), (2,), (-1,)):
            with self.assertRaises(ValueError):
                compile_dial([3]).rows(*args)


if __name__ == '__main__':
    unittest.main()
