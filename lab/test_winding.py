"""Recover winding from contacts, and verify integral boundary factors directly."""
from collections import Counter
from itertools import combinations
import unittest

if __package__:
    from . import winding
    from .test_face_atlas import decode, ref_routes
else:
    import winding
    from test_face_atlas import decode, ref_routes


def factors(cells):
    """Integral d3 factors for a small complex, cancelling unit pivots."""
    rows = sorted(tuple(sorted(s)) for s in cells if len(s) == 3)
    cols = sorted(tuple(sorted(s)) for s in cells if len(s) == 4)
    def coefficient(t, q):
        if not set(t) < set(q):
            return 0
        return (-1)**next(j for j, x in enumerate(q) if x not in t)

    a = [[coefficient(t, q) for q in cols] for t in rows]
    out = []
    while a and a[0]:
        pivot = min(((abs(v), i, j) for i, row in enumerate(a)
                     for j, v in enumerate(row) if v), default=None)
        if pivot is None:
            break
        value, i, j = pivot
        row = a.pop(i)
        for r in a:
            if r[j] % row[j] != 0:
                raise AssertionError("Need another Euclidean reduction")
            q = r[j] // row[j]
            for k in range(len(r)):
                r[k] -= q * row[k]
            r.pop(j)
        # Column operations eliminate the rest of the selected row.
        if any(v % value for v in row):
            raise AssertionError("Pivot must divide the rest of its row")
        out.append(value)
    return out


class TestWinding(unittest.TestCase):
    def test_secret_boards(self):
        common = "1234 1345 2456 1247 2457 3457 "
        unique = ("1346 2346 1456 1347", "1246 1346 1457 3467", "2346 1456 1467 3467")
        for d in range(3):
            model = winding.instance(d)
            self.assertEqual({tuple(f) for f in model["forbidden"]},
                             {tuple(map(int, s)) for s in (common+unique[d]).split()})
            cells = decode(model)
            self.assertEqual(Counter(map(len, cells)), dict(enumerate((1,7,21,35,25,6,1))))
            self.assertEqual([k for k in [1,2,7] if {3,4,6,k} in cells], [[7],[2],[1]][d])
            a, b, c = winding.stations(d).values()
            self.assertEqual([ref_routes(cells, x, y) for x,y in ((a,b),(a,c),(b,c))],
                             [(4,12),(6,684),(4,18)])
            # Torsion of H2 is the torsion of the cokernel of d3 because
            # its quotient by H2 is the free subgroup im d2 of C1.
            diag = factors(cells)
            self.assertEqual(diag, [1]*19 + ([] if d == 0 else [d]))
            bank = winding.atlas.face_lift.compile_bank(model)
            moves = winding.atlas.face_lift.triangle.lift(bank)["moves"]
            self.assertEqual(sum(m.get("bar",8) <= 7 for m in moves), 4)

    def test_degree_and_projection(self):
        for d in range(13):
            path = winding.circuit(d)
            n = max(3, d+1)
            self.assertEqual(len(set(path)), n*n)
            total = 0
            for (i,u), (j,v) in zip(path, path[1:]+path[:1]):
                self.assertNotEqual(i == j, u == v)
                total += {0: 0, 1: 1, n-1: -1}[(j-i) % n]
            self.assertEqual(total, d*n)
            if d <= 5:
                cells = decode(winding.instance(d))
                self.assertEqual(cells, winding.atlas.faces(winding.build(d)[1]))


if __name__ == "__main__":
    unittest.main()
