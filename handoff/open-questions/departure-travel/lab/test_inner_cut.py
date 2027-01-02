"""Exact finite checks for research/universal/inner_cut.md.

Runs the written deformation on sampled plays with fractions. A pose is
(z, y): ordinary readings and y = 2 q - 1. Consecutive poses share a closed
half and an allowed face, and every change of half passes a sample with y = 0.
Run with python -B lab/test_inner_cut.py (about ten seconds, no output files).
"""
from fractions import Fraction as Q
from itertools import pairwise
import random
import unittest

SQUARE = [{0, 1}, {1, 2}, {2, 3}, {3, 0}]
HOLLOW = [{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]
PATH = [{0, 1}, {1, 2}, {2, 3}]
STEPS = [Q(0), Q(1, 7), Q(1, 2), Q(5, 6), Q(1)]


def unit(i, k=Q(1), n=4):
    return tuple(k if j == i else Q(0) for j in range(n))


def near(a, b, faces):
    used = {i for z in (a[0], b[0]) for i, x in enumerate(z) if x}
    return a[1]*b[1] >= 0 and any(used <= f for f in faces)


def level(a):
    return sum(a[0])+abs(a[1])


def travel(path):
    """Variation of the readings, of y and of the level."""
    pairs = list(pairwise(path))
    return (sum(abs(x-y) for a, b in pairs for x, y in zip(a[0], b[0])),
            sum(abs(a[1]-b[1]) for a, b in pairs),
            sum(abs(level(a)-level(b)) for a, b in pairs))


def bill(path, P, d, c):
    v, y, r = travel(path)
    return d*v+P*y+c*r


def blend(a, b, s):
    return [(tuple((1-s)*x+s*y for x, y in zip(p[0], q[0])), (1-s)*p[1]+s*q[1])
            for p, q in zip(a, b)]


def press(path):
    """Radius, the play pressed on that diamond, and the two radial terms."""
    R = min(map(level, path))
    flat = []
    for z, y in path:
        x = sum(z)
        keep = max(R-abs(y), 0)
        flat.append((tuple(keep*i/x if x else Q(0) for i in z), max(-R, min(R, y))))
    ins, outs = [], []
    low = Q(1)
    for _, y in path:
        low = min(low, -y)
        ins.append(max(low-R, 0))
    low = Q(1)
    for _, y in reversed(path):
        low = min(low, y)
        outs.append(max(low-R, 0))
    return R, flat, ins, outs[::-1]


def offset(flat):
    """Smallest visit near the top ray followed by one near the bottom ray."""
    best = top = None
    for z, y in flat:
        x = sum(z)
        top = x+max(-y, 0) if top is None else min(top, x+max(-y, 0))
        here = max(top, x+max(y, 0))
        best = here if best is None else min(best, here)
    return best


def valid_cuts(flat):
    n = len(flat)
    top = [not any(z) and y > 0 for z, y in flat]
    bottom = [not any(z) and y < 0 for z, y in flat]
    return [i for i in range(n) if not any(top[:i+1]) and not any(bottom[i:])]


def spoke(pose, R, sign):
    """Constant-label samples from a pole of radius R to a pose, pole first."""
    z, y = pose
    x = sum(z)
    if not x:
        return [pose, pose]
    out = [(tuple(Q(0) for _ in z), sign*R)]
    if y*sign < 0:
        out.append((tuple(R*i/x for i in z), Q(0)))
    return out+[pose]


def add_radial(flat, ins, outs):
    return [(z, y-a+b) for (z, y), a, b in zip(flat, ins, outs)]


class Cut(unittest.TestCase):
    def walk(self, path, P, d, c, faces):
        for a, b in pairwise(path):
            assert near(a, b, faces)
        E = bill(path, P, d, c)
        R, flat, ins, outs = press(path)
        inner = add_radial(flat, ins, outs)
        # Stage A
        for a, b in zip(path, inner):
            self.assertTrue(near(a, b, faces))
            self.assertLessEqual(level(b), 1)
        for s in STEPS:
            self.assertLessEqual(bill(blend(path, inner, s), P, d, c), E)
        if R == 0:
            self.assertGreaterEqual(E, 2*P+2*c)
            return 'center'
        arc = bill(flat, P, d, 0)
        self.assertEqual(bill(inner, P, d, c), arc+2*(P+c)*(1-R))
        k = offset(flat)
        self.assertLessEqual(k, R)
        margin = (2*P+3*d-c)/(2*(P+d))
        if k < R:
            self.assertGreaterEqual(arc, (P+d)*(6*R-4*k))
        # Stage B
        S = R if k >= margin*R else k/margin
        if S < R:
            for s in STEPS:
                T = (1-s)*R+s*S
                self.assertLessEqual(T*arc/R+2*(P+c)*(1-T), E)
        if S == 0:
            return 'turned'
        # Stage C, for every valid cut and not only the weighted one
        cuts = valid_cuts(flat)
        self.assertTrue(cuts)
        for cut in (cuts[0], cuts[len(cuts)//2], cuts[-1]):
            pose = flat[cut]
            self.assertTrue(any(pose[0]))
            before = arc
            for i in range(0, cut+1):
                new = spoke(flat[i], R, -1)[:-1]+flat[i:]
                now = bill(new, P, d, 0)
                self.assertLessEqual(now, before)
                before = now
            for j in range(len(flat)-1, cut-1, -1):
                new = (spoke(pose, R, -1)[:-1]+flat[cut:j+1]
                       + spoke(flat[j], R, 1)[:-1][::-1])
                now = bill(new, P, d, 0)
                self.assertLessEqual(now, before)
                before = now
            self.assertEqual(before, 2*(P+d)*R)
            self.assertLessEqual(2*(P+d)*S+2*(P+c)*(1-S), E)
        # Local adjustment
        low = [min(abs(p[1]) for p in path[:i+1]) for i in range(len(path))]
        high = [min(abs(p[1]) for p in path[i:]) for i in range(len(path))]
        goal = [min(p[0][j]+a+b for p, a, b in zip(path, low, high)) for j in range(4)]
        m = sum(goal)
        if m:
            fixed = []
            for i, (z, y) in enumerate(path):
                v = tuple(min(goal[j], min(p[0][j]+b for p, b in zip(path[i:], high[i:])))
                          + min(goal[j], min(p[0][j]+a for p, a in zip(path[:i+1], low[:i+1])))
                          - goal[j] for j in range(4))
                self.assertTrue(all(0 <= a <= b for a, b in zip(v, z)))
                fixed.append((tuple(R*x/m for x in v), (1-sum(v)/m)*(1 if y > 0 else -1)))
            self.assertEqual(bill(fixed, P, d, c), 2*P+2*c-2*R*(c-d))
            for s in STEPS:
                self.assertLessEqual(bill(blend(path, fixed, s), P, d, c), E)
        return 'shrunk' if S < R else 'plain'

    def test_random(self):
        rng = random.Random(7)
        seen = {}
        for faces in (SQUARE, HOLLOW, PATH):
            for unit_ in (4, 6):
                poses = []
                for f in faces:
                    labels = sorted(f)
                    for _ in range(300):
                        cuts = [rng.randint(0, unit_) for _ in range(len(labels)+1)]
                        total = max(sum(cuts), unit_)
                        z = [Q(0)]*4
                        for i, a in zip(labels, cuts):
                            z[i] = Q(a, total)
                        poses.append((tuple(z), rng.choice((-1, 0, 0, 1))*Q(cuts[-1], total)))
                for _ in range(120):
                    zero = (Q(0),)*4
                    path = [(zero, Q(-1))]
                    for _ in range(rng.randint(2, 10)):
                        choice = [p for p in rng.sample(poses, 60) if near(path[-1], p, faces)]
                        if choice:
                            path.append(rng.choice(choice))
                    # leave legally towards the top
                    z, y = path[-1]
                    if y < 0:
                        x = sum(z)
                        path.append((z if x else unit(0), Q(0)))
                    path.append((zero, Q(1)))
                    for P, d, c in ((1, 1, Q(9, 2)), (Q(1, 4), 1, Q(3)), (3, 1, Q(5)), (1, 2, Q(2))):
                        kind = self.walk(path, Q(P), Q(d), Q(c), faces)
                        seen[kind] = seen.get(kind, 0)+1
        print(seen)
        self.assertGreater(seen['plain'], 1000)

    def test_tight_turns(self):
        """Three traverses of the square with both turns cut short."""
        zero = (Q(0),)*4
        seen = {}
        for k in (Q(0), Q(1, 50), Q(1, 10), Q(1, 3), Q(1, 2)):
            for lower in (k, k/2, Q(0)):
                def mix(a, b, s):
                    return tuple((1-s)*x+s*y for x, y in zip(unit(a), unit(b)))
                one, two = mix(0, 1, k), mix(2, 1, k)
                if lower:
                    two = tuple(x+y for x, y in zip(unit(1, k), unit(2, 1-k)))
                path = [(zero, Q(-1)), (one, Q(0)), (unit(1, k), 1-k), (two, Q(0)),
                        (unit(2, lower), lower-1), (mix(2, 3, Q(1, 2)), Q(0)), (zero, Q(1))]
                for gap in (Q(1, 100), Q(1, 2), Q(2)):
                    P, d = Q(1), Q(1)
                    c = 2*P+3*d-gap
                    E = bill(path, P, d, c)
                    self.assertEqual(E, (P+d)*(6-2*k-2*lower))
                    kind = self.walk(path, P, d, c, SQUARE)
                    seen[kind] = seen.get(kind, 0)+1
        print(seen)
        self.assertTrue(seen['shrunk'] and seen['turned'])


if __name__ == '__main__':
    unittest.main()
