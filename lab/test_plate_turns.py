"""Exact checks of the fixtures used in the unrestricted plate-motion proofs."""

from fractions import Fraction as F
from itertools import combinations, product
import unittest

if __package__:
    from .test_plate_paths import components_and_loops, free_leg, plate, whole_poses
else:
    from test_plate_paths import components_and_loops, free_leg, plate, whole_poses


def faces(vertices):
    """All legal cubes, expressed as one interval per coordinate."""
    intervals = (0, 0), (1, 1), (0, 1)
    for cube in product(intervals, repeat=len(next(iter(vertices)))):
        if all(v in vertices for v in product(*(set(s) for s in cube))):
            yield cube


def corners_on_arm(k, i, lane):
    """Material in one named aperture, represented by transverse unit cells."""
    return {(x % 8, z) for x, _, z in plate(i, k)
            if 0 <= x-8*lane < 6 and z in (0, 1)}


def adjacent_tabs(n, stations):
    half, right, top = n//2, 2*n, 6*n
    band = half, half+1
    body = [((8, right-8), (8, n-8), (8, top-8)),
            ((right-8, right-1), band, (top-16, top-15)),
            ((right-16, right-15), band, (top-8, top-1))]
    wall = []
    for t in stations:
        fixed = half+t, half+t+1
        wall.extend([((right+1, right+8), fixed, (top-12, top-11)),
                     ((right-12, right-11), fixed, (top+1, top+8))])
    return body, wall


def trigonometry(t):
    """Rational parametrization by the tangent of half the angle."""
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def rolled_center(c, s, u, v):
    half = (c+abs(s))/2
    return 2+u+half, v+half+abs(s)-s


class PlateTurns(unittest.TestCase):
    def test_chain_coordinates(self):
        # All ordering patterns on four vertices, including tied and zero
        # weights. Positive face coordinates must form one chain.
        indices = range(4)
        nonempty = [set(c) for k in range(1, 5) for c in combinations(indices, k)]
        for weights in product(range(5), repeat=4):
            if not sum(weights):
                continue
            b = [F(w, sum(weights)) for w in weights]
            chain = []
            for face in nonempty:
                level = min(b[i] for i in face)
                outside = max((b[i] for i in indices if i not in face), default=0)
                if level > outside:
                    chain.append((face, len(face)*(level-outside)))
            self.assertEqual(chain[-1][0], {i for i in indices if b[i]})
            self.assertTrue(all(a[0] < z[0] for a, z in zip(chain, chain[1:])))
            maximum = max(w for _, w in chain)
            cube = [(face, w/maximum) for face, w in chain]
            self.assertEqual(max(w for _, w in cube), 1)
            total = sum(w for _, w in cube)
            recovered = [sum(w/len(face) for face, w in cube if i in face)/total
                         for i in indices]
            self.assertEqual(b, recovered)

    def test_rolled_arm_junctions(self):
        # The largest possible offsets in x and z are the extremes that
        # matter for the two linear coordinates in the inverse rotation.
        for sign, j in product((-1, 1), range(1, 11)):
            c, s = trigonometry(sign*F(j, 100))
            q = abs(s)
            self.assertLessEqual(c+5*q, 2)
            for hx, hz, side in product((-1, 1), (-1, 1), (1, 5)):
                x = 3+hx*(1-(c+q)/2)
                z = 1+hz*(1-(c+5*q)/2)
                a = c*(side-x)+s*(1-z)
                b = -s*(side-x)+c*(1-z)
                self.assertLess(abs(a), F(5, 2))
                self.assertLess(abs(b), F(1, 2))

    def test_unrolling_both_ways(self):
        for sign in (-1, 1):
            c, s = trigonometry(sign*F(1, 6))
            offsets = list(product((0, 2-c-abs(s)), (0, 2-c-3*abs(s))))
            for j in range(10, -1, -1):
                c, s = trigonometry(sign*F(j, 60))
                for u, v in offsets:
                    x, z = rolled_center(c, s, u, v)
                    for a, b in product((-1, 1, 5), (-1, 1)):
                        px = x+(c*a-s*b)/2
                        pz = z+(s*a+c*b)/2
                        self.assertTrue(2 <= px <= (4 if a <= 1 else 6))
                        self.assertTrue(0 <= pz <= 2)
                    if not j:
                        self.assertEqual((x, z), (u+F(5, 2), v+F(1, 2)))

    def test_all_starting_faces(self):
        # Forced filler plates never move. Inserting their lanes translates
        # the last active lane rigidly, leaving these local footprints intact.
        for k, expected in [(2, (2, 0)), (3, (1, 1))]:
            vertices = set(whole_poses(k))
            self.assertEqual(components_and_loops(vertices), expected)
            stops = {(i, r): corners_on_arm(k, i, r)
                     for i in range(k) for r in (0, 1)}
            self.assertEqual(set.union(*stops.values()),
                             set(product((0, 5), (0, 1))))
            for face in faces(vertices):
                for (i, r), cells in stops.items():
                    (x0, x1), (z0, z1) = face[k+2*r:k+2*r+2]
                    # Test the swept five-by-one arm against each stop cell
                    # over the entire range of this rod face. If there
                    # is any overlap, the plate must already clear in depth.
                    for x, z in cells:
                        if x0 < x+1 and x < x1+5 and z0 < z+1 and z < z1+1:
                            self.assertEqual(face[i], (1-r, 1-r))

    def test_long_plate_sweep_margins(self):
        for m in (5, 64, 1000):
            d = F(5, 8*m+2)
            self.assertLess(d, F(1, 8))
            for i in range(3):
                left, right = -1-i, 8*m+1
                max_sine = F(1, right-left)
                self.assertLess(max_sine, d)
                for extent in (6-left, right-8*(m-1)):
                    self.assertLess(extent*max_sine, 2*d)

    def test_corner_tabs(self):
        # No angle sampling. PlateMargin.tab_row bounds the whole aligned
        # branch. These are the translating witnesses for its winding loops.
        for n in (65536, 2**30):
            stations = [n//2+i for i in (-8, 0, 8)]
            body, wall = adjacent_tabs(n, stations)
            widths = 2*n, 2*n, 6*n
            self.assertTrue(free_leg(body, wall, widths, (0, 0, 0), (0, n, 0)))
            for t in stations:
                loop = [(0, t-2, 0), (8, t-2, 8), (8, t+2, 8),
                        (0, t+2, 0), (0, t-2, 0)]
                for a, b in zip(loop, loop[1:]):
                    self.assertTrue(free_leg(body, wall, widths, a, b))
                for x, z in ((4, 4), (8, 4), (4, 8)):
                    p = (x, t, z)
                    self.assertFalse(free_leg(body, wall, widths, p, p))


if __name__ == "__main__":
    unittest.main()
