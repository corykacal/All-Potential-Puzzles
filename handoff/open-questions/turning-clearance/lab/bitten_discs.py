"""Two overlapping discs with circular bites. Exact free set, thresholds and examples.

Run: python bitten_discs.py            prints the table of research/universal/bitten_discs.md
Discs have radius R, axles D apart, and a bite is a circle of radius R + e whose centre lies D from
the axle. Angles are in radians inside, in degrees in the printout. Notation as in the note:
f half angle of the lens, m half width of a bite on its own rim, r half width over which a bite
clears the neighbour's nearest rim point, d one click.
"""
import math
from fractions import Fraction as Q

DEG = math.pi / 180


class Disc:
    """Design numbers of a pair of equal discs."""

    def __init__(self, R, D, e=0.0):
        assert R < D < 2 * R and e >= 0
        self.R, self.D, self.e = R, D, e
        self.k = D / R
        self.q = (2 * R * e + e * e) / (4 * R * D)
        self.f = math.acos(D / (2 * R))
        self.m = math.acos((R * R + D * D - (R + e) ** 2) / (2 * R * D))
        self.r = 2 * math.asin(math.sqrt(self.q / (self.k - 1)))
        self.t = self.m - self.f

    def g(self, a):
        """Largest offset b in the same sense that still covers the rim of disc 2 when disc 1 is a off."""
        s = math.sin(a / 2)
        if s <= 0:
            return math.pi
        x = self.q / s - self.k * s
        return -math.pi if x < -1 else self.m + a / 2 + math.asin(min(1, x))

    def free(self, off1, off2):
        """Exact test for one bite on each disc. Offsets are signed, counterclockwise positive."""
        a, b = off1, off2
        if abs(a) <= self.t or abs(b) <= self.t:
            return True
        if a * b < 0:
            return False
        a, b = abs(a), abs(b)
        return b <= self.g(a) and a <= self.g(b)

    def free_bites(self, offs1, offs2):
        """Several bites, one from each disc at a time. If both discs have two bites near the lens, two
        pairs can share the work and this misses some free positions. offs are the signed angles by which each bite misses the neighbour."""
        return any(self.free(a, b) for a in offs1 for b in offs2)

    def ring_limit(self, steps=20000):
        """min over a of a + g(a): an even ring of discs turns through exactly when d is at most this."""
        lo, hi = max(self.t, 1e-12), max(self.r, self.t) + 1e-9
        if self.q == 0:
            return self.f
        return min(a + self.g(a) for a in (lo + (hi - lo) * i / steps for i in range(steps + 1)))

    def worst(self):
        """Largest s for which both discs can be s off their bites. Closed form."""
        c = math.cos(self.f) - self.q
        sm = math.sin(self.m)
        return 2 * math.atan((sm + math.sqrt(sm * sm + 12 * self.q * c)) / (6 * c))

    def trimmed(self, eta):
        """The smallest solid left when a print loses up to eta everywhere or its axle shifts by eta."""
        return Disc(self.R - eta, self.D, self.e + 2 * eta)


def covered(disc, offs1, offs2, x, y):
    """Is the point (x, y) inside a bite? Axles at (0,0) and (D,0). Used as an independent check."""
    D, rho2 = disc.D, (disc.R + disc.e) ** 2
    for a in offs1:
        if (x - D * math.cos(a)) ** 2 + (y - D * math.sin(a)) ** 2 <= rho2:
            return True
    for b in offs2:
        if (x - D + D * math.cos(b)) ** 2 + (y + D * math.sin(b)) ** 2 <= rho2:
            return True
    return False


def lens_points(disc, n=60):
    """Points of the lens, boundary included, most of them near the boundary."""
    R, D, f = disc.R, disc.D, disc.f
    pts = []
    for i in range(n + 1):
        u = -f + 2 * f * i / n
        for x, y in ((R * math.cos(u), R * math.sin(u)), (D - R * math.cos(u), R * math.sin(u))):
            for s in (1e-9, 1e-3, .03, .2, .5, .8):
                pts.append(((1 - s) * x + s * D / 2, (1 - s) * y))
    return pts


def separate_six_clicks(R, D, e):
    """Exact rational test of m < 30 degrees, which is all that six clicks need."""
    R, D, e = Q(R), Q(D), Q(e)
    c = (R * R + D * D - (R + e) ** 2) / (2 * R * D)
    return c > 0 and c * c > Q(3, 4)


def ring_passes(disc, d, steps=4000):
    """Certificate that an even ring turns through a click d: (a, d - a) is free for all a in [0, d].

    Each piece [a0, a1] is settled at once, because g falls. The slack must exceed 1e-9."""
    for i in range(steps):
        a0, a1 = d * i / steps, d * (i + 1) / steps
        b0, b1 = d - a1, d - a0
        if a1 < disc.t or b1 < disc.t:
            continue
        if not (b1 + 1e-9 < disc.g(a1) and a1 + 1e-9 < disc.g(b1)):
            return False
    return True


def rhombus(disc, d=36 * DEG):
    """Four discs with ten clicks, locked on whole clicks, that turn through together.

    Returns axles, bite angles and the sense of each disc."""
    D, c = disc.D, 72 * DEG
    P = [(0, 0), (D, 0), (D + D * math.cos(c), D * math.sin(c)), (D * math.cos(c), D * math.sin(c))]
    bites = [(0, 108), (72, 144), (180, 288), (252, 324)]
    return P, [tuple(b * DEG for b in t) for t in bites], [-1, 1, -1, 1]


def wrap(a):
    return (a + math.pi) % (2 * math.pi) - math.pi


def board_free(disc, P, bites, turn):
    """Are all discs of a board apart? Exact when one bite a side is near the lens."""
    for i in range(len(P)):
        for j in range(i):
            dx, dy = P[j][0] - P[i][0], P[j][1] - P[i][1]
            dist = math.hypot(dx, dy)
            if dist >= 2 * disc.R:
                continue
            assert abs(dist - disc.D) < 1e-9
            w = math.atan2(dy, dx)
            if not disc.free_bites([wrap(b + turn[i] - w) for b in bites[i]],
                                   [wrap(b + turn[j] - w - math.pi) for b in bites[j]]):
                return False
    return True


def main():
    for name, disc in (("Elbow Room", Disc(28, 50.75, .8)), ("no clearance", Disc(28, 50.75)),
                       ("trimmed by 1 mm", Disc(28, 50.75, .8).trimmed(1))):
        v = [x / DEG for x in (disc.f, disc.m, disc.r, disc.worst(), disc.ring_limit())]
        print(f"{name:16} f {v[0]:.2f}  m {v[1]:.2f}  r {v[2]:.2f}  both off at most {v[3]:.2f}"
              f"  m+r {v[1]+v[2]:.2f}  even ring turns through up to {v[4]:.2f}")
    print("six clicks, bites on neighbouring clicks separate (exact):",
          separate_six_clicks(28, Q(203, 4), Q(4, 5)))
    lo, hi = 0.0, 2.62
    while hi - lo > 1e-6:
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if Disc(28, 50.75, .8).trimmed(mid).m < 30 * DEG else (lo, mid)
    print(f"Elbow Room keeps m < 30 degrees until {lo:.3f} mm is lost everywhere")
    for n in range(4, 13):
        d = 2 * math.pi / n
        e = Disc(28, 50.75, .8)
        print(n, "clicks:", "all boards" if e.m < d / 2 else
              "no bites on neighbouring clicks" if e.m + e.r < d else
              "even rings slip through" if ring_passes(e, d) else "not covered")


if __name__ == "__main__":
    main()
