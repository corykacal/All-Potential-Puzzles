"""Fixed five-coordinate launch, exposing lines and terminal-price telescope."""
from fractions import Fraction as F
import unittest

if __package__:
    from .convex_words import simplex
else:
    from convex_words import simplex


D = 32
H = D**2
C = F(1, 4)
BASE = (H//8, 5*H//8, H//8, H//8)
GAMMA = F(9, 16)
ALPHA = F(BASE[1]+1, H)
BETA = F(BASE[1], H)
LIMIT = ALPHA*D/(D-1)
ETA = F(1, H)


def actions():
    """Common correction -|u-c|, and min(du,2), (v+1)/5, 1."""
    for i, updates in enumerate([[(0, 0, 0)], [(D, 0, 0), (0, 0, 2)],
                                 [(0, F(1, 5), F(1, 5))], [(0, 0, 1)]]):
        for slope in (1, 0, -1):
            for u, v, w in updates:
                u, w = u+slope, w-C*slope
                yield i, tuple(r+a for r, a in zip(BASE, (-u-v-w, u, v, w)))


ROWS = tuple(actions())


def dot(a, x):
    return sum(ai*xi for ai, xi in zip(a, x))


def stream(t, steps):
    points = [(0, C*t, F(0), 1)]
    for _ in range(steps):
        _, u, v, _ = points[-1]
        points.append((0, min(D*u, 2), (v+1)/5, 1))
    return points


def envelope(phi):
    return tuple(min(dot(a, phi) for j, a in ROWS if j == i)
                 for i in range(4))


def chosen(phi, bias=0):
    rows = []
    sign = bias if phi[1] == C else (1 if phi[1] < C else -1)
    target = BASE[1]+sign
    for i, m in enumerate(envelope(phi)):
        grad = target + (D if i == 1 and D*phi[1] < 2 else 0)
        rows.append(next(a for j, a in ROWS if i == j and dot(a, phi) == m
                         and a[1] == grad))
    return rows


def backward(points, final, bias=0):
    out = [tuple(F(x) for x in final)]
    for phi in reversed(points[:-1]):
        cols = zip(*chosen(phi, bias))
        out.append(tuple(dot(out[-1], col)/H for col in cols))
    return out[::-1]


def launch(t, u):
    return LIMIT + (BETA-LIMIT)*t, C*(LIMIT*t + (BETA-LIMIT)*u)


def relaxed(points, t, u, guarded):
    """All necessary path inequalities including all convex mixtures.

    State per point is (x0+1,x1+1,x2+1,theta1,theta2). Eliminate the
    witness d by its lower estimate at each reference machine step.
    """
    dim = 5*len(points)
    rows = []

    def le(terms, bound, equal=False):
        a = [0]*dim
        for i, x in terms:
            a[i] += x
        rows.append((a, bound))
        if equal:
            rows.append(([-x for x in a], -bound))

    theta, prod = launch(t, u)
    le([(3, 1)], theta, True)
    for i, coord in enumerate([0, C*t, 0]):
        le([(i, 2)], 2+coord-prod, True)
    for k, phi in enumerate(points):
        j = 5*k
        for l in range(3):
            le([(j+l, 1)], 4)
        le([(j+3, -1)], -GAMMA)
        le([(j+3, 1), (j+4, 1)], 1)
        if k+1 == len(points):
            break
        if guarded:
            le([(j, -2)], -1)
        nxt = points[k+1]
        common = envelope(phi)[0]
        linear = [(j+l+8, nxt[l+1]) for l in range(2)]
        linear += [(j+l+3, -H*phi[l+1]) for l in range(2)]
        for i, a in ROWS:
            terms = [(j+5+i % 3, 2)] + [(j+l % 3, -2*v) for l, v in enumerate(a)]
            le(terms + linear, 2-2*H+a[3]-int(i == 3)-common)
    return simplex(rows, [0]*dim) is not None


class FixedClock(unittest.TestCase):
    def test_minimum_rows_and_price(self):
        for _, a in ROWS:
            self.assertEqual(sum(a), H)
            self.assertGreater(min(a), 0)
            self.assertGreater(a[1], GAMMA*H)
        for n in range(1, 8):
            t = F(1, D**n)
            points = stream(t, n+3)
            self.assertEqual(points[n][1], C)
            self.assertEqual(points[n][2], (1-F(1, 5**n))/4)
            self.assertEqual(points[n+1][1], 2)
            for phi, nxt in zip(points, points[1:]):
                m = envelope(phi)
                self.assertEqual(tuple(v-m[0] for v in m), nxt)
            theta, prod = launch(t, t*t)
            for j in range(4):
                p = backward(points, [int(i == j) for i in range(4)])
                self.assertEqual(p[0][1], theta)
                self.assertEqual(dot(p[0][1:3], points[0][1:3]), prod)
                bill = prod
                for k, (phi, nxt) in enumerate(zip(points, points[1:])):
                    value = dot(p[k][1:3], phi[1:3])
                    following = dot(p[k+1][1:3], nxt[1:3])
                    g = following-H*value
                    self.assertEqual(H*p[k][3]-p[k+1][3], envelope(phi)[0]+g)
                    bill += g/F(H**(k+1))
                    self.assertEqual(bill, following/F(H**(k+1)))

    def test_exposing_slopes(self):
        for n in range(1, 7):
            t = F(1, D**n)
            points = stream(t, n+1)
            for z in (-1, 1):
                prob = backward(points, [0, 1, 0, 0], z)[0][1]
                self.assertEqual(prob, launch(t, t*t)[0]+z*ETA*t)
                for x in (t/2, t, t*2):
                    y = 2*t*x-t*t
                    error = C*((x-t)*prob+launch(x,y)[0]*t-launch(t,t*t)[0]*t)
                    error += launch(t,t*t)[1]-launch(x,y)[1]
                    self.assertEqual(error, C*z*ETA*t*(x-t))

    def test_halting_and_tangent(self):
        for n in (1, 2):
            t = F(1, D**n)
            pts = stream(t, n+2)
            self.assertTrue(relaxed(pts[:-1], t, t*t, True))
            self.assertFalse(relaxed(pts, t, t*t, True))
            self.assertTrue(relaxed(pts, t, t*t, False))
            # The whole tangent, except for contact, eventually fails even
            # before imposing the halt guard. Try one point on either side.
            for x in (t/2, t*2):
                self.assertFalse(relaxed(pts, x, 2*t*x-t*t, False))

    def test_mixed_launch_prices(self):
        def encode(y):
            return tuple(1+v/32 for v in y)+(2-sum(y)/32,)

        gmax = 4*H+4
        cap_cost = 64*(gmax+8)
        eps = min(F(1, 8*gmax), F(1, 48*H*(cap_cost+200*H)), F(1, 10*H))
        for t in (F(1, D), F(1, H)):
            target = encode((F(8), F(8), t, t*t))
            price = F(113, 2)+F(1, D-1)-F(12, D)+2*eps*launch(t, t*t)[1]
            self.assertTrue(56 < price < 57)
            for s, v in ((t, t*t), (F(0), F(1, 4)), (F(1, 4), F(0))):
                prob, fee = launch(s, v)
                # Permit the entire continuation price range by using its
                # lower endpoint, even for deliberately incompatible codes.
                for frac in (F(0), F(1, H), F(1, 2), F(1)):
                    source = encode((8-6*frac, 8-6*frac, (1-frac)*s+frac, (1-frac)*v))
                    pot = max(0, (1-frac)*C*s+2*frac-C*t, 2*frac)
                    pot += ((1-frac)*prob+frac)*C*t
                    for scale in (F(0), F(1, D), F(1)):
                        excess = scale*((1-frac)*fee-frac*gmax-pot)
                        distance = sum(abs(scale*a-b) for a, b in zip(source, target))
                        self.assertGreaterEqual(excess+cap_cost*distance, 0)

    def test_scalar_windows(self):
        # Check marker generation and all active 5+5 coordinate projections
        # on the small auxiliary relation b_1 = a_1/2 in the unit cube.
        blocks = [[F(1, 2**i), F(0), F(1, 4), F(1), F(0)] for i in range(8)]
        samples = [0, 0, 0, F(3, 4), F(3, 4), 0]
        for block in blocks:
            samples.extend(v/4 for v in block)
            samples.append(1)
        hits = []
        for j in range(len(samples)-10):
            z = samples[j:j+11]
            self.assertLessEqual(abs(z[6]-4*z[0]), 3)
            self.assertLessEqual(abs(z[8]-4*(z[0]+z[1])), 5)
            if z[5] == 1:
                hits.append(j)
                self.assertEqual(z[0], 2*z[6])
                self.assertEqual([4*x for x in z[6:]], blocks[j//6])
            else:
                self.assertLessEqual(abs(z[5]), F(1, 4))
        self.assertEqual(hits, list(range(6, 48, 6)))


if __name__ == "__main__":
    unittest.main()
