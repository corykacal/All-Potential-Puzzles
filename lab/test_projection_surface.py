"""Check projected costs against actual polyhedral panels and rational plays."""
from fractions import Fraction as F
from itertools import combinations, pairwise
import unittest

if __package__:
    from .filtration import chains, compile_board, square, turns
    from .projection_surface import Surface, diagram, trim
else:
    from filtration import chains, compile_board, square, turns
    from projection_surface import Surface, diagram, trim


def segment_intersection(p, q, vertices):
    """Closed interval in [0,1] on which p+t(q-p) lies in this panel."""
    def sub(a, b):
        return tuple(u-v for u, v in zip(a, b))

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    def cross(a, b):
        return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))

    start, end = F(0), F(1)

    def impose(u, v):
        # Intersect with the half-line (1-t)u+tv >= 0.
        nonlocal start, end
        if min(u, v) >= 0:
            return
        if u == v:
            end = F(-1)
        elif u < v:
            start = max(start, F(u, u-v))
        else:
            end = min(end, F(u, u-v))

    a, b = vertices[:2]
    axis = sub(b, a)
    if len(vertices) == 2:
        for u, v in zip(cross(axis, sub(p, a)), cross(axis, sub(q, a))):
            impose(u, v)
            impose(-u, -v)
        impose(dot(axis, sub(p, a)), dot(axis, sub(q, a)))
        impose(dot(axis, sub(b, p)), dot(axis, sub(b, q)))
    else:
        normal = cross(axis, sub(vertices[2], a))
        assert dot(normal, normal) > 0
        u, v = dot(normal, sub(p, a)), dot(normal, sub(q, a))
        impose(u, v)
        impose(-u, -v)
        for a, b in pairwise(vertices+(vertices[0],)):
            inward = cross(normal, sub(b, a))
            impose(dot(inward, sub(p, a)), dot(inward, sub(q, a)))
    return start, end


def along_surface(model, path):
    panels = list(model.panels())
    for p, q in pairwise(path):
        low, high = sorted((p[2], q[2]))
        intervals = [segment_intersection(p, q, panel) for panel in panels
                     if min(v[2] for v in panel) <= high and max(v[2] for v in panel) >= low]
        covered = 0
        for a, b in sorted(intervals):
            if a <= covered:
                covered = max(b, covered)
        if covered < 1:
            return False
    return True


def passes(readings, caps):
    return all(x <= y for x, y in zip(readings, caps, strict=True))


def shares(n, total):
    for cuts in combinations(range(1, total+n), n-1):
        yield tuple(F(b-a-1, total) for a, b in pairwise((0, *cuts, total+n)))


class ProjectionSurface(unittest.TestCase):
    def test_full_segments(self):
        board = Surface(3, ((0, 1, 2), (0, 2), (1, 2)))
        for u in ((1, 0, 0), (F(1, 8), F(1, 4), F(5, 8)), (F(1, 3),)*3):
            path = board.canonical(u)
            self.assertTrue(along_surface(board, path))
            self.assertFalse(along_surface(board, [path[0], path[-1]]))
        for u in ((1, 1, 0), (0, 0, 0)):
            self.assertFalse(passes(board.bill(board.canonical(u)), board.limits((3, 2, 2))))

    def test_readouts_and_trim(self):
        board = Surface(4, ((0, 1, 2, 3), (0, 2), (1, 2), (2, 3)))
        for u in shares(4, 10):
            readings = board.bill(board.canonical(u))
            thresholds = [sum(min(1, 5*u[i]) for i in g) for g in board.groups]
            self.assertEqual(readings, board.limits(thresholds))
            v = trim(u)
            for w in (v, tuple((x+y)/2 for x, y in zip(u, v))):
                self.assertTrue(passes(board.bill(board.canonical(w)), readings))
            self.assertLessEqual(sum(x > 0 for x in v), thresholds[0])

    def test_sphere(self):
        board = Surface(5, (tuple(range(5)),))
        self.assertEqual(board.limits([4]), (46, 2, 25, 69))
        self.assertEqual(board.limits([5]), (46, 2, 25, 71))
        for i in range(1, 6):
            for ids in combinations(range(5), i):
                u = tuple(F(int(x in ids), i) for x in range(5))
                cost = board.bill(board.canonical(u))
                self.assertEqual(cost[-1], 61+2*i)
                self.assertEqual(passes(cost, board.limits([4])), i < 5)

    def test_diagrams(self):
        for data in (square(), turns('++'), turns('+-')):
            machine = compile_board(data)
            board, budgets = diagram(data)
            for grade, caps in budgets.items():
                expected = set(chains(machine, grade))
                support = [p for i in (1, 2) for p in combinations(range(board.n), i)]
                observed = {p for p in support if passes(board.limits(
                    [len(set(g).intersection(p)) for g in board.groups]), caps)}
                self.assertEqual(observed, {s for s in expected if len(s) <= 2})
                if expected:
                    face = max(expected, key=len)
                    u = [F(int(i in face), len(face)) for i in range(board.n)]
                    self.assertTrue(passes(board.bill(board.canonical(u)), caps))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Surface(3, ((3,),))
        with self.assertRaises(ValueError):
            trim((1, 1))


if __name__ == '__main__':
    unittest.main()
