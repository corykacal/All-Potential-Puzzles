"""Exact checks for research/travel/price_boundary.md.

This machine steps from (0,1/4) to a constant absorbing code.
The LP allows arbitrary convex mixtures of launch and continuation.
"""
from fractions import Fraction as F
from itertools import pairwise, product
from math import ceil
import sys
import unittest

if __package__:
    from .convex_words import simplex
else:
    from convex_words import simplex


LAM = F(1, 32)
B = 32**2
G = 4*B+4
MASS = 6*(1+LAM)
DELTA = 1/(4*MASS)
ZA = 1+LAM/(2*(1-LAM))
ZB = ZA+2
C = 12*(G+4)
EPS = min(F(1, 8*G), LAM**2/(48*(C+200*B)), LAM**2/10)
INITIAL = (0, F(1, 4))
MARKER = (8, 8, 0, 0)
HALT = (2, 0)
RUN = (F(1, 2), F(1, 4))
FULL = "--full" in sys.argv and __name__ == "__main__"
if FULL:
    sys.argv.remove("--full")


def rows(code):
    """Positive stochastic rows with B times the relative output (0,u,v,1)."""
    return [(F(1, 8)-F(z, B), F(5, 8), F(1, 8), F(1, 8)+F(z, B))
            for z in (0, *code, 1)]


def dot(left, right):
    return sum(a*b for a, b in zip(left, right, strict=True))


def add(*vectors):
    return tuple(map(sum, zip(*vectors, strict=True)))


def encode(mass, y):
    return tuple(mass+F(1, 32)*a for a in y)+(2*mass-F(1, 32)*sum(y),)


UPPER = encode(1, MARKER)


def target(first, r):
    base = 65 if first == "A" else 68
    return base+6*r-(2*MASS+F(1, 2)-1/(1-LAM))*LAM**r


def slot(first, i):
    return "AB"[(int(first == "B")+i) % 2]


def witness(first, r, code):
    """Construct the scaled chain directly from backwards distributions."""
    count = sum(slot(first, i) == "B" for i in range(r+1))
    actions = rows(code)
    dist = [(F(0), F(1), F(0), F(0))]
    for _ in range(count-1):
        dist.append(tuple(dot(dist[-1], col) for col in zip(*actions)))
    theta = [v[1:3] for v in reversed(dist)]
    state = MARKER
    poses = [(0,)*11]
    prefix = 0
    j = 0
    for i in range(r+1):
        scale = LAM**i
        x = encode(scale, [scale*t for t in state])
        assert all(a <= u for a, u in zip(x, UPPER))
        if slot(first, i) == "B":
            s = INITIAL if j == 0 else code
            price = dot(theta[j], s)
            if j:
                price -= B*dot(state[2:], state[:2])
            state = (*s, *theta[j])
            prefix += scale*price
            assert prefix == scale*dot(theta[j], s)
            j += 1
            z = ZB-scale/4+EPS*scale*price
        else:
            z = ZA+scale/4
        p = encode(scale*LAM, [scale*LAM*t for t in state])
        order = x+p if slot(first, i) == "A" else p+x
        poses.append(tuple(3-t for t in order)+(z,))
    return 2*r+3+2*sum(sum(abs(x-y) for x, y in zip(a, b)) for a, b in pairwise(poses))


class Form(dict):
    """Affine expressions in the LP. Index -1 is the constant."""
    def __add__(self, other):
        result = Form(self)
        for k, x in (other if isinstance(other, Form) else {-1: other}).items():
            result[k] = result.get(k, 0)+x
        return result

    __radd__ = __add__

    def __mul__(self, value):
        return Form({k: v*value for k, v in self.items()})

    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other


def optimize(first, r, code, cut):
    """Independent exact minimization on a folded trajectory."""
    n = 0
    inequalities = []

    def var():
        nonlocal n
        n += 1
        return Form({n-1: 1})

    def pair(limit):
        a, b = var(), var()
        inequalities.append(a+b-limit)
        return a, b

    def box(limit):
        a, b = var(), var()
        inequalities.extend((a-limit, b-limit))
        return a, b

    def free_block():
        scale = var()
        return encode(scale, (*box(8*scale), *pair(scale)))

    def computer():
        # Launch part.
        launch = var()
        theta = pair(launch)
        x0 = tuple(launch*u for u in UPPER)
        y0 = encode(launch, (*(launch*t for t in INITIAL), *theta))
        # Continuation part. Forward and backward readings are local.
        actions = rows(code)
        post = tuple(var() for _ in range(4))
        mass = sum(post)
        pre = tuple(dot(post, col) for col in zip(*actions))
        s, t = box(2*mass), box(2*mass)
        d = B*pre[3]-post[3]
        g = var()-G*mass
        inequalities.append(g-G*mass)
        for desired, row in zip((0, *t, mass), actions):
            inequalities.append(desired-B*dot(row, (0, *s, mass))-g+d)
        x1 = encode(mass, (*s, *pre[1:3]))
        y1 = encode(mass, (*t, *post[1:3]))
        return add(x0, x1), add(y0, y1), dot(theta, INITIAL)+g

    bill = Form()
    previous = None
    for i in range(r+1):
        a = slot(first, i) == "A"
        if a:
            v = output = free_block()
            q = 0
        else:
            v, output, q = computer()
        x = add(v, free_block())
        p = tuple(LAM*w for w in output)
        inequalities.extend(z-u for z, u in zip(x, UPPER))
        if cut and not a:
            inequalities.append(32*p[0]-F(33, 6)*sum(p))
        width = DELTA*sum(x+p)
        # A and B are vertically separated. Choose the optimal endpoints.
        if a:
            z = ZA+width if r else ZA
        else:
            z = ZB-width+EPS*q
        block = tuple(3-t for t in (x+p if a else p+x))
        if previous is None:
            bill += z+sum(block)
        else:
            last, height = previous
            bill += height-z if a else z-height
            for t, u in zip(last, block):
                travel = var()
                inequalities.extend((t-u-travel, u-t-travel))
                bill += travel
        previous = block, z

    def vec(expr):
        return [expr.get(i, 0) for i in range(n)]

    constraints = [(vec(row), -row.get(-1, 0)) for row in inequalities]
    result = simplex(constraints, vec(-bill))
    if result is None or min(result) < 0 or any(dot(row, result) > bound
                                               for row, bound in constraints):
        raise ArithmeticError("LP infeasible or replay failed")
    return 2*r+3+2*(bill.get(-1, 0)+dot(vec(bill), result))


class PriceBoundary(unittest.TestCase):
    def test_machine(self):
        for code in (RUN, HALT):
            actions = rows(code)
            for row in actions:
                self.assertGreater(min(row), 0)
                self.assertEqual(sum(row), 1)
                self.assertGreater(row[1], F(1, 2))
            for current in (INITIAL, code):
                value = tuple(B*dot(row, (0, *current, 1)) for row in actions)
                self.assertEqual(tuple(x-value[0] for x in value), (0, *code, 1))

    def test_orbit(self):
        for first, r, code in product("AB", (1, 2, 3, 5, 12, 33, 150), (RUN, HALT)):
            bill = witness(first, r, code)
            self.assertGreaterEqual(bill, target(first, r))
            self.assertLessEqual(bill-target(first, r), 8*EPS*LAM**(r-2))
            self.assertEqual(ceil(bill), (65 if first == "A" else 68)+6*r)

    def test_short_programs(self):
        for first, cut in product("AB", (True, False)):
            v = optimize(first, 0, RUN, cut)
            self.assertEqual(ceil(v), 53 if first == "A" else 57)
        for first, r, code, cut in (("A", 1, RUN, True), ("B", 2, RUN, True),
                                    ("B", 2, HALT, False), ("B", 2, HALT, True)):
            v = optimize(first, r, code, cut)
            self.assertGreaterEqual(v, target(first, r))
            self.assertEqual(ceil(v), (65 if first == "A" else 68)+6*r)

    def test_delay(self):
        alpha = min(map(min, rows(HALT)))
        self.assertLess(39*EPS*B*alpha/LAM, LAM/24)
        m = next(i for i in range(32) if 13*LAM**i < 2*EPS*B*alpha)
        self.assertEqual(m, 6)
        # Start B, first halt at N=1, so j=4.
        self.assertGreater(target("B", 10)+2*EPS*B*alpha*LAM**4, 128)

    @unittest.skipUnless(FULL, "pass --full for the 19- and 21-visit programs")
    def test_late_programs(self):
        for r, threshold in ((9, 122), (10, 129)):
            v = optimize("B", r, HALT, True)
            self.assertEqual(ceil(v), threshold)
            self.assertGreaterEqual(v-target("B", r),
                                    2*EPS*B*min(map(min, rows(HALT)))*LAM**4)


if __name__ == "__main__":
    unittest.main()
