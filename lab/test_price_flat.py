"""Exact polygonal tests for the endpoint theorem in price_flat.md."""
from fractions import Fraction as F
from itertools import pairwise, product
import unittest


def variation(seq):
    return sum(abs(v-u) for u, v in pairwise(seq))


def section(path, t):
    for (l, x), (r, y) in pairwise(path):
        if l <= t <= r:
            return x+(y-x)*(t-l)/(r-l)
    raise ValueError(t)


def split(path, levels):
    out = [path[0]]
    for (l, x), (r, y) in pairwise(path):
        out.extend(sorted((l+(z-x)*(r-l)/(y-x), z) for z in set(levels)
                          if min(x, y) < z < max(x, y)))
        out.append((r, y))
    return out


def integrate(lines):
    """Integral on [0,1] of the product of affine factors given at endpoints."""
    coeffs = [F(1)]
    for x, y in lines:
        new = [F(0)]*(len(coeffs)+1)
        for j, v in enumerate(coeffs):
            new[j] += v*x
            new[j+1] += v*(y-x)
        coeffs = new
    return sum(c/(j+1) for j, c in enumerate(coeffs))


def envelopes(path, t):
    q = section(path, t)
    return (max([q]+[x for j, x in path if j <= t]),
            min([q]+[x for j, x in path if j >= t]))


def clip01(z):
    return min(F(1), max(F(0), z))


class Profile:
    def __init__(self, a, b, m):
        self.a, self.b, self.m = a, b, m
        self.c = (a+b)/2
        self.width = b-a
        self.d = min(a, 1-b)
        self.cap = 1+2*m+2*self.width
        self.k = 1+6*(m+self.width)/self.d
        self.eta = min(self.d/4, self.width/(32*(1+self.k)))

    def density(self, path, descending):
        """Exact R and integral mean. No temporal sampling."""
        a, b, c, h = self.a, self.b, self.c, self.eta
        levels = [x for _, x in path]+[a, b, b-h, a+h, c-h, c, c+h]
        path = split(path, levels)
        data = []
        for t, q in path:
            f, g = envelopes(path, t)
            lines = (f-b+h, a+h-g, h-abs(q-c)) if descending else (b-f, g-a)
            data.append((t, b-f, g-a, [max(F(0), z) for z in lines]))
        area = moment = F(0)
        gap = min(max(l, r) for _, l, r, _ in data)
        for (s, l, r, x), (t, u, v, y) in pairwise(data):
            if l > r and u < v:
                gap = min(gap, l+(u-l)*(l-r)/(l-r+v-u))
            factors = list(zip(x, y))
            area += (t-s)*integrate(factors)
            moment += (t-s)*integrate([*factors, (s, t)])
        return gap, moment/area if area else None

    def p(self, x):
        return min(x/self.a, F(1), (1-x)/(1-self.b))


def paths(p):
    """Minimum label, or height held constant during the overshoots."""
    a, b, m = p.a, p.b, p.m
    yield [F(0), b, p.c, p.c, a, F(1)], False
    yield [F(0), a, b, F(1)], False
    for reflect, hold, turns, scale in product((False, True), (False, True),
                                               (1, 3), (1, 3, 5, 7, 10)):
        low, high = (1-b, 1-a) if reflect else (a, b)
        center = (low+high)/2
        reserve = turns*(1 if hold else 1+m/(1-high))
        step = p.eta*scale/(8*reserve)
        peaks = [high+step, high]*(turns-1)+[high+step]
        q = [F(0), *peaks, center, low+reserve*step, F(1)]
        if reflect:
            q = [1-x for x in reversed(q)]
        yield q, hold


class EndpointTests(unittest.TestCase):
    PROFILES = [(F(1, 4), F(3, 4), F(1)), (F(1, 8), F(2, 3), F(1, 2)),
                (F(1, 3), F(7, 8), F(5))]

    def test_endpoint(self):
        for specs in self.PROFILES:
            p = Profile(*specs)
            for q, hold in paths(p):
                with self.subTest(profile=specs, progress=q, hold=hold):
                    self.check_path(p, q, hold)

    def check_path(self, p, q, hold):
        path = [(F(i, len(q)-1), x) for i, x in enumerate(q)]
        a, b, k, eta = p.a, p.b, p.k, p.eta
        gap, t = p.density(path, True)
        self.assertGreaterEqual(gap, 0)
        chi = clip01(3-4*gap/eta)
        old = path
        if chi:
            self.assertIsNotNone(t)
            f, g = envelopes(path, t)
            self.assertLess(abs(f-b), eta)
            self.assertLess(abs(g-a), eta)
            self.assertLessEqual(abs(section(path, t)-p.c), 3*eta)
            cap = min(f, b)-k*max(0, b-f)
            floor = max(g, a)+k*max(0, g-a)
            self.assertTrue(a <= floor < section(path, t) < cap <= b)
            old = split(path, [a, b, cap, floor])
            new = [(s, min(x, cap) if s <= t else max(x, floor)) for s, x in old]
        else:
            old = new = split(path, [a, b])
        # Hold y=m off the plateau on each internal excursion by increasing
        # h. Along these arcs both old y and the interpolated y are monotone
        # on each knot interval, so the following variations are exact.
        plateau = [s for s, x in old if a <= x <= b]
        heights = [p.m/p.p(x) if hold and plateau[0] <= s <= plateau[-1] else p.m
                   for s, x in old]
        self.assertLessEqual(max(heights), p.m+1)
        original = [x for _, x in old]
        clipped = [x for _, x in new]
        delta = [h*(p.p(y)-p.p(x)) for h, x, y in zip(heights, original, clipped)]
        self.assertLessEqual(variation(delta), variation(original)-variation(clipped))
        previous = p.cap
        for z in (0, chi/3, chi, 1):
            values = [x+z*(y-x) for x, y in zip(original, clipped)]
            price = variation(values)+variation([h*p.p(x) for h, x in zip(heights, values)])
            self.assertLessEqual(price, previous)
            if z == 0 and len(q) > 4:
                self.assertEqual(price, p.cap)
            previous = price
        adjusted = [(s, x+chi*(y-x)) for (s, x), y in zip(old, clipped)]
        _, standard = p.density(adjusted, False)
        if gap == 0:
            self.assertIsNone(standard)
        else:
            self.assertIsNotNone(standard)
        frac = clip01(2-4*gap/eta)
        cut = frac*(t or 0)+(1-frac)*(standard or 0)
        f, g = envelopes(adjusted, cut)
        self.assertLessEqual(f, b)
        self.assertGreaterEqual(g, a)

    def test_no_old_selector(self):
        for specs in self.PROFILES:
            p = Profile(*specs)
            for n in (1, 2, 5, 25, 100):
                e = p.eta/2**n
                for x, y in ((p.b+e, p.a+(1+p.m/(1-p.b))*e),
                             (p.b-(1+p.m/p.a)*e, p.a-e)):
                    path = [(F(i, 3), q) for i, q in enumerate((F(0), x, y, F(1)))]
                    _, cut = p.density(path, False)
                    self.assertTrue(cut < F(1, 3) if x > p.b else cut > F(2, 3))


def direction(x, y):
    """Counterclockwise angle in quadrant units starting at the bottom."""
    slope = x/(abs(x)+abs(y))
    return slope if y <= 0 else 2-slope


def sign(x):
    return int(x > 0)-int(x < 0)


class CompatibleCone(unittest.TestCase):
    def test_unequal_prices(self):
        for prices, p in product(((1, 2, 7), (2, 3, 5, 13)), (1, 3)):
            apex = p+2*prices[0]+prices[1]
            labels = range(len(prices))
            for n in (1, 3, 5, 7):
                cheapest = None
                words = ([i] for i in labels)
                for _ in range(n-1):
                    words = [w+[i] for w in words for i in labels if w[-1] != i]
                for w in words:
                    # At radius one use full arcs. At other radii add a
                    # radial path at each end of the scaled angular walk.
                    fee = sum(p+2*prices[i] for i in w)
                    cheapest = fee if cheapest is None else min(cheapest, fee)
                    if n > 1:
                        self.assertGreaterEqual(fee, p+2*apex)
                if n == 3:
                    self.assertEqual(cheapest, p+2*apex)
            for radius in (F(1, 8), F(1, 2), F(1)):
                points = [(F(x, 8), F(y, 8)) for x, y in product(range(9), repeat=2)
                          if radius*8 <= x+y <= 8]
                for d in prices:
                    def project(x, y):
                        return (2*d*min(x, radius)+p*(radius-min(y, radius)))/(2*d+p)

                    for (x, y), (u, v) in product(points, repeat=2):
                        actual = (2*d+p)*abs(project(x, y)-project(u, v))
                        bound = 2*d*abs(min(x, radius)-min(u, radius))
                        bound += p*abs(min(y, radius)-min(v, radius))
                        self.assertLessEqual(actual, bound)

    def test_laps(self):
        grid = [(F(x, 2), F(y, 2)) for x, y in product(range(-2, 3), repeat=2)
                if abs(x)+abs(y) <= 2]
        lower, upper = (F(0), F(-1)), (F(0), F(1))
        paths = []
        for seq in product(grid, repeat=3):
            path = (lower, *seq, upper)
            if all(x*u >= 0 and y*v >= 0 for (x, y), (u, v) in pairwise(path)):
                paths.append(path)
        for s, r in product((-1, 1), (F(1, 4), F(1, 2), F(1))):
            paths.append((lower, (0, -r), (s*r, 0), (0, r), (-s*r, 0),
                          (0, -r), (s*r, 0), (0, r), upper))
        for path in paths:
            radii = [abs(x)+abs(y) for x, y in path]
            rho = min(radii)
            if rho:
                angles = [direction(x, y) for x, y in path]
                end = sum((v-u+2) % 4-2 for u, v in pairwise(angles))
            else:
                end = 0
            for d, p in ((1, 1), (1, 4), (4, 1)):
                self.check_cone(path, rho, end, F(d), F(p))

    def check_cone(self, path, rho, end, d, p):
        # Each leg stays in a closed quadrant, so all radii are affine.
        def cost(route, apex):
            return (d*variation([x for x, _ in route])
                    + p*variation([y for _, y in route])
                    + apex*variation([abs(x)+abs(y) for x, y in route]))

        apex = 2*p+3*d
        old = cost(path, apex)
        if abs(end) >= 6:
            self.assertEqual(old, 2*p+2*apex)
            self.assertLess(cost(path, apex+1), 2*p+2*(apex+1))
        if abs(end) != 2:
            rho = F(0)
        self.assertGreaterEqual(old, 2*p+2*d*rho+2*apex*(1-rho))
        # Refine exactly at both clipping thresholds.
        knots = [path[0]]
        for a, b in pairwise(path):
            cuts = {(rho-abs(u))/(abs(v)-abs(u)) for u, v in zip(a, b)
                    if min(abs(u), abs(v)) < rho < max(abs(u), abs(v))}
            for t in sorted(cuts):
                knots.append(tuple(u+t*(v-u) for u, v in zip(a, b)))
            knots.append(b)
        inner = []
        radial = []
        for i, (x, y) in enumerate(knots):
            u = (d*min(abs(x), rho)+p*(rho-min(abs(y), rho)))/(d+p)
            ix, iy = sign(x)*u, sign(y)*(rho-u)
            self.assertEqual(abs(ix)+abs(iy), rho)
            inner.append((ix, iy))
            low = max(0, min(-v for _, v in knots[:i+1])-rho)
            high = max(0, min(v for _, v in knots[i:])-rho)
            radial.append((ix, iy-low+high))
            self.assertEqual(abs(ix)+abs(iy-low+high), rho+low+high)
        self.assertLessEqual(cost(inner, apex), cost(path, 0)-2*p*(1-rho))
        self.assertLessEqual(cost(radial, apex), old)


if __name__ == "__main__":
    unittest.main()
