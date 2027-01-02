"""Exact swept-box checks for the examples in research/universal/plate_paths.md."""
from itertools import combinations, product
import unittest


def hollow(x, y, z):
    """PlatesOnRods.Plan.hollow with two plates and two rods."""
    window = 0 <= x < 16 and 2 <= x % 8 <= 3 and 0 <= z <= 1
    if 0 <= y < 6 and y % 3:
        return -1 - y // 3 <= x <= 16 and -1 <= z <= 5 - y // 3
    if y in (-1, 7):
        return 0 <= x < 16 and 2 <= x % 8 <= 5 and 0 <= z <= 1
    return window and (-1 - x // 8 <= y <= 8 - x // 8)


def plate(i, n=2):
    """Two opposite clauses. With two bits the third slot repeats a."""
    return {(x, 3*i + 1, z)
            for x in range(-1 - i, 17) for z in range(-1, 4 + n - i)
            if x < 0 or x == 16 or z == -1 or z >= 2 or x % 8 >= 6
            or (z == 0 and x % 8 == 5*i)
            or (z == 1 and i == 2 % n and x % 8 in (0, 5))}


def rod(r, n=2):
    a = 8*r
    core = {(a + 2, y, 0) for y in range(-1-r, 3*n+3-r)}
    ends = {(a + x, y, 0) for x in (3, 4) for y in (-1, 3*n+1)}
    arms = {(a + x, 3*i+1+r, 0) for x in range(5) for i in range(n)}
    return core | ends | arms


def whole_poses(n):
    """Test actual occupied cells at the wall-allowed stops of all parts."""
    for s in product(range(2), repeat=n+4):
        plates = {(x, y+s[i], z) for i in range(n) for x, y, z in plate(i, n)}
        rods = {(x+s[n+2*r], y, z+s[n+2*r+1])
                for r in range(2) for x, y, z in rod(r, n)}
        if plates.isdisjoint(rods):
            yield s


def rank_mod_two(columns):
    """Columns are sets of row indices. Addition is symmetric difference."""
    basis = {}
    for column in columns:
        while column:
            pivot = max(column)
            if pivot not in basis:
                basis[pivot] = column
                break
            column = column ^ basis[pivot]
    return len(basis)


def components_and_loops(vertices):
    """Compute the first two Betti numbers from all edges and filled squares."""
    def turn(s, i):
        return s[:i] + (1,) + s[i+1:]

    edges = {(s, i) for s in vertices for i, bit in enumerate(s)
             if bit == 0 and turn(s, i) in vertices}
    faces = []
    for s, i in edges:
        for j in range(i):
            square = {(s, i), (s, j), (turn(s, i), j), (turn(s, j), i)}
            if square <= edges:
                faces.append(square)
    rank = rank_mod_two({s, turn(s, i)} for s, i in edges)
    return len(vertices)-rank, len(edges)-rank-rank_mod_two(faces)


def obstacles(p, q):
    """Possible differences of cell origins. None denotes the exterior wall.

    Relative shifts on the five legs are less than two cells on each axis.
    A pair with any integer difference outside [-2,2] cannot meet.
    """
    for d in product(range(-2, 3), repeat=3):
        for x, y, z in p:
            v = x + d[0], y + d[1], z + d[2]
            if (v in q if q is not None else not hollow(*v)):
                yield d
                break


def shortcut(scale, drift):
    def pose(y, x, d):
        return ((0, y, 0), (0, scale-y, 0),
                (x, -d, 0), (scale-x, d, 0), (0, 0, 0))
    return (pose(0, scale, 0), pose(0, scale, drift),
            pose(scale//2, scale, drift), pose(scale//2, 0, drift),
            pose(scale, 0, drift), pose(scale, 0, 0))


def separates(d, i, j, scale, width, start, end):
    """One oriented separating axis throughout the leg, by affinity."""
    for k in range(3):
        u = d[k]*scale + start[j][k] - start[i][k]
        v = d[k]*scale + end[j][k] - end[i][k]
        if min(u, v) >= width or max(u, v) <= -width:
            return True
    return False


def tabs(n, stations):
    """Body and housing tabs in a 2 by 2 by 6 chamber. Units are 1/n."""
    body = [((8, 2*n-8), (8, n-8), (8, 6*n-8)),
            ((2*n-8, 2*n-1), (n//2, n//2+1), (3*n, 3*n+1)),
            ((n, n+1), (n//2, n//2+1), (6*n-8, 6*n-1))]
    wall = []
    for t in stations:
        band = n//2+t, n//2+t+1
        wall.extend([((2*n+1, 2*n+8), band, (3*n+4, 3*n+5)),
                     ((n+4, n+5), band, (6*n+1, 6*n+8))])
    return body, wall


def free_leg(body, wall, widths, start, end):
    """Check strict separation, including the outside of the padded chamber."""
    for box in body:
        swept = [(lo+min(a, b), hi+max(a, b))
                 for (lo, hi), a, b in zip(box, start, end)]
        if any(lo <= -8 or hi >= width+8
               for (lo, hi), width in zip(swept, widths)):
            return False
        for tab in wall:
            if not any(b < c or d < a for (a, b), (c, d) in zip(swept, tab)):
                return False
    return True


class PlatePaths(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        pieces = plate(0), plate(1), rod(0), rod(1), None
        cls.pairs = {(i, j): list(obstacles(pieces[i], pieces[j]))
                     for i, j in combinations(range(5), 2)}

    def test_square_and_hexagon(self):
        self.assertEqual(components_and_loops(set(product(range(2), repeat=2))),
                         (1, 0))
        for n, expected in [(2, (2, 0)), (3, (1, 1))]:
            full = set(whole_poses(n))
            visible = {s[:n] for s in full}
            self.assertEqual(visible, {s for s in product(range(2), repeat=n)
                                       if 0 < sum(s) < n})
            self.assertEqual(components_and_loops(visible), expected)
            self.assertEqual(components_and_loops(full), expected)

    def test_threshold(self):
        # Fixed walls, equal trim, then more trim on the walls than the movers.
        for m, w in [(4, 0), (3, 3), (2, 6)]:
            scale = 24
            path = shortcut(scale, m+w)
            for a, b in zip(path, path[1:]):
                for (i, j), differences in self.pairs.items():
                    width = scale - m - (w if j == 4 else m)
                    for d in differences:
                        self.assertTrue(separates(d, i, j, scale, width, a, b),
                                        (m, w, i, j, d, a, b))

    def test_below_threshold(self):
        # Hold the two plates in the middle. The two arms hit their stops.
        for m, w in [(3, 0), (2, 2), (1, 6)]:
            mid = shortcut(24, m+w)[2]
            for i, j in [(1, 2), (0, 3)]:
                self.assertTrue(any(not separates(d, i, j, 24, 24-2*m, mid, mid)
                                    for d in self.pairs[i, j]))

    def test_tabs(self):
        for n in (64, 4096):
            stations = [n//2 + i for i in (-8, 0, 8)]
            body, wall = tabs(n, stations)
            widths = (2*n, 2*n, 6*n)
            self.assertTrue(free_leg(body, wall, widths, (0, 0, 0), (0, n, 0)))
            for t in stations:
                loop = [(0, t-2, 0), (8, t-2, 8), (8, t+2, 8),
                        (0, t+2, 0), (0, t-2, 0)]
                for a, b in zip(loop, loop[1:]):
                    self.assertTrue(free_leg(body, wall, widths, a, b))
                for x, z in [(4, 4), (4, 8), (8, 4)]:
                    p = (x, t, z)
                    self.assertFalse(free_leg(body, wall, widths, p, p))


if __name__ == "__main__":
    unittest.main()
