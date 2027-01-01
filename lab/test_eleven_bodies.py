"""Exact enumeration of the two-projection argument in eleven_bodies.md."""
from fractions import Fraction as Q
from itertools import combinations, product
import unittest

if __package__:
    from .test_loose_dimension import COLORS, MARK, P
else:
    from test_loose_dimension import COLORS, MARK, P


def fits(height, coords, pairs):
    """Project the union directly using barycentric coordinates."""
    a, b, z = coords
    ci, cj, ck = height
    for v, w in pairs:
        r, s = a / MARK[v], b / MARK[w]
        if r+s <= 1 and r*ci + s*cj + (1-r-s)*ck == z:
            return True
    return False


def false_hits(height, v, w, pairs):
    """All ratios ti/tj permitting a rival triangle at positive weights.

    At each candidate scale down so both real and proposed masses fit,
    then independently replay membership in the triangle union.
    """
    ci, cj, ck = height
    for u, z in pairs:
        r, s = MARK[v]/MARK[u], MARK[w]/MARK[z]
        if r == 1 or s == 1:
            assert (u, z) != (v, w)
            continue
        ratio = -(cj-ck)*(s-1)/((ci-ck)*(r-1))
        if ratio > 0:
            tj = Q(1) / (1+ratio+r*ratio+s)
            ti = ratio*tj
            point = (ti*MARK[v], tj*MARK[w], ti*ci+tj*cj+(1-ti-tj)*ck)
            assert fits(height, point, pairs)
            yield ratio


class ElevenBodies(unittest.TestCase):
    def test_all_rival_triangles(self):
        q = P**4+2
        shared = (Q(q, q+1), Q(1, q+1), Q(0))
        seen = 0
        for i, j in combinations(range(3), 2):
            k = 3-i-j
            pairs = [(v, w) for v, w in product(COLORS[i], COLORS[j]) if v < w]
            alpha = (shared[j]-shared[k])/(shared[i]-shared[k])
            self.assertGreater(alpha.denominator, P**4)
            for first, second in [
                ((0, 0, 1), (shared[i], shared[j], shared[k])),
                ((Q(1, 2), Q(1, 2), 0), (Q(1, q+1), Q(q, q+1), 0))]:
                for v, w in product(COLORS[i], COLORS[j]):
                    if (v, w) in pairs:
                        for t, u in [(Q(1, 3), Q(1, 4)), (0, 1), (1, 0), (0, 0)]:
                            for a, b, c in (first, second):
                                point = (t*MARK[v], u*MARK[w], a*t+b*u+c*(1-t-u))
                                self.assertTrue(fits((a, b, c), point, pairs))
                    else:
                        left = set(false_hits(first, v, w, pairs))
                        right = set(false_hits(second, v, w, pairs))
                        self.assertTrue(left.isdisjoint(right))
                        # Repeating the first projection cannot reject these cases.
                        seen += len(left)
        self.assertGreater(seen, 0)


if __name__ == '__main__':
    unittest.main()
