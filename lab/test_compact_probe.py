"""The shell witness from research/departure/compact_probe.md, in rational coordinates."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest


NORTH = (0, 0, 1)
SOUTH = (0, 0, -1)
EQUATOR = [(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)]


def area(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (c[0]-a[0])*(b[1]-a[1])


def det(a, b, c):
    return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))


def triangulate():
    # Map the full outer boundary to north, inner square to the equator.
    center = (F(1, 2), F(1, 2))
    outer = [(0, 0), (1, 0), (1, 1), (0, 1)]
    inner = [tuple((x+F(1, 2))/2 for x in p) for p in outer]
    for j in range(4):
        i = j-1
        yield (center, inner[i], inner[j]), (SOUTH, EQUATOR[i], EQUATOR[j])
        yield (inner[i], outer[i], outer[j]), (EQUATOR[i], NORTH, NORTH)
        yield (inner[i], outer[j], inner[j]), (EQUATOR[i], NORTH, EQUATOR[j])


def sphere(u, t):
    for (a, b, c), values in triangulate():
        p = (u, t)
        weights = (area(p, b, c), area(a, p, c), area(a, b, p))
        if min(weights) >= 0:
            return tuple(sum(w*x for w, x in zip(weights, col))/area(a, b, c)
                         for col in zip(*values))
    raise ValueError("point outside square")


def request(s, u, t):
    if t < s:
        return s, sphere(u, t/s)
    return t, NORTH


class CompactProbe(unittest.TestCase):
    def test_degree(self):
        counts = Counter()
        signed = Counter()
        self.assertEqual(sum(area(*face) for face, _ in triangulate()), 2)
        for face, image in triangulate():
            self.assertGreater(area(*face), 0)
            if len(set(image)) < 3:
                continue
            octant = tuple(map(sum, zip(*image)))
            counts[octant] += 1
            signed[octant] += det(*image)
        self.assertEqual(counts, Counter(product((-1, 1), repeat=3)))
        self.assertEqual(set(signed.values()), {-1})

    def test_stem_clock_and_caps(self):
        grid = [F(i, 8) for i in range(9)]
        for u, t in product(grid, repeat=2):
            point = sphere(u, t)
            self.assertEqual(sum(map(abs, point)), 1)
            if u in (0, 1) or t in (0, 1):
                self.assertEqual(point, NORTH)
        for j in (1, 3, 10, 50):
            s = F(1, 2**j)
            for u in grid:
                self.assertEqual(request(s, u, F(0)), (s, NORTH))
                self.assertEqual(request(s, u, s), (s, NORTH))
                for t in grid + [s/3, s, 2*s]:
                    r, direction = request(s, u, t)
                    self.assertEqual(r, max(s, t))
                    if t >= s:
                        self.assertEqual((r, direction), request(F(0), u, t))
                    if u in (0, 1):
                        self.assertEqual(direction, NORTH)


if __name__ == "__main__":
    unittest.main()
