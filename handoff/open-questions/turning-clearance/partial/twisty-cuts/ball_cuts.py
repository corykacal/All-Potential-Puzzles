"""When does a ball with two turning caps need endless cuts?

Two caps of the same angle t sit on a ball about the axes x and y. The axes meet at the angle
alpha. Cap x turns by 1/n of a circle and cap y by 1/m. A turn moves only the points in its cap.

A play that keeps a point p inside the right cap at every step is a path of cap centres, and all
its centres lie within t of p. So a path can be played by some point exactly when its centres fit
in one cap of angle t. This program searches those paths. It gives

* `best_word`: the smallest cap that holds the endless path of a repeated word, such as "turn x,
  turn y, turn x, turn y ...", whose product has infinite order. Any larger cap has a point with
  an endless orbit, so this is an upper bound for the limit. `two_letter` is its closed formula
  for words of two turns.
* `certify`: a proof by finite search that every path dies in a smaller cap, so all orbits are
  finite there. Each dead end carries a witness: weights that average two or three cap centres to
  a point closer to the middle of the ball than the cut plane. The witnesses are checked again
  with 50 digits.
* `orbit`: a direct simulation of one point.

Axis angles are given by the signed square of their cosine, so 0 is a right angle, 1/9 is
70.53 degrees and -1/5 is 116.57 degrees.

    python -B ball_cuts.py                the table of safe caps
    python -B ball_cuts.py 3 4 0          one case: turns 1/3 and 1/4, perpendicular axes
    python -B ball_cuts.py orbit 3 3 0 63.5 64    largest orbits near the best centre
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import acos, atan2, cos, degrees, gcd, pi, radians, sin, sqrt
import random
import sys

getcontext().prec = 50


def dec_pi():
    def arctan_inv(k):
        total, term, n = D(0), D(1) / k, 1
        while abs(term) > D(10) ** -55:
            total += term / n if n % 4 == 1 else -term / n
            term /= k * k
            n += 2
        return total
    return 4 * (4 * arctan_inv(5) - arctan_inv(239))


PI = dec_pi()


def dec_cos_sin(angle):
    c, s, term, k = D(0), D(0), D(1), 0
    while abs(term) > D(10) ** -55 or k < 4:
        if k % 2 == 0:
            c += term if k % 4 == 0 else -term
        else:
            s += term if k % 4 == 1 else -term
        k += 1
        term = term * angle / k
    return c, s


def axis(square):
    """Cosine and sine of the angle between the axes, 50 digits."""
    square = Q(square)
    size = D(abs(square).numerator) / D(square.denominator)
    c = size.sqrt()
    return (-c if square < 0 else c), (1 - size).sqrt()


def rotation(a, c, s):
    x, y, z = a
    k = 1 - c
    return ((c + x * x * k, x * y * k - z * s, x * z * k + y * s),
            (y * x * k + z * s, c + y * y * k, y * z * k - x * s),
            (z * x * k - y * s, z * y * k + x * s, c + z * z * k))


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def act(a, v):
    return tuple(a[i][0] * v[0] + a[i][1] * v[1] + a[i][2] * v[2] for i in range(3))


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


class Ball:
    """The two axes and all turns, once in floats and once with 50 digits."""

    def __init__(self, n, m, square):
        self.n, self.m, self.square = n, m, Q(square)
        c, s = axis(square)
        one, zero = D(1), D(0)
        self.exact_axes = ((one, zero, zero), (c, s, zero))
        self.exact = [[rotation(self.exact_axes[t], *dec_cos_sin(2 * PI * k / order)) for k in range(order)]
                      for t, order in ((0, n), (1, m))]
        self.axes = tuple(tuple(map(float, a)) for a in self.exact_axes)
        self.turns = [[tuple(tuple(map(float, r)) for r in g) for g in family] for family in self.exact]
        self.alpha = atan2(float(s), float(c))


def finite_group(ball, limit=130):
    """Size of the group of the whole turns if it is at most `limit`, else None."""
    def key(g):
        return tuple(round(x * 1e6) + 0 for r in g for x in r)
    gens = [ball.turns[0][1 % ball.n], ball.turns[1][1 % ball.m]]
    start = ball.turns[0][0]
    seen, todo = {key(start)}, [start]
    while todo:
        g = todo.pop()
        for h in gens:
            k = mul(h, g)
            if key(k) not in seen:
                seen.add(key(k))
                todo.append(k)
                if len(seen) > limit:
                    return None
    return len(seen)


def phi(q):
    r, p, x = q, 2, q
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            r -= r // p
        p += 1
    return r - r // x if x > 1 else r


def quaternion(ball, word):
    """Half angle form of the turns in `word`, which alternate x, y, x, y ... The last is done first."""
    q = (1.0, 0.0, 0.0, 0.0)
    for place, k in enumerate(word):
        kind = place % 2
        h = pi * k / (ball.n, ball.m)[kind]
        a, b, c, d = cos(h), *(sin(h) * t for t in ball.axes[kind])
        p, x, y, z = q
        q = (p * a - x * b - y * c - z * d, p * b + x * a + y * d - z * c,
             p * c - x * d + y * a + z * b, p * d + x * c - y * b + z * a)
    return q


def infinite_order(ball, word):
    """Does the product of the turns in `word` have infinite order?

    It turns by some angle w, and cos(w/2) is a polynomial in cos and sin of pi/n and pi/m and in
    cos alpha. So it lies in a field of degree at most phi(L)*2, where L = lcm(4, 2n, 2m). If w/2 is
    p/q of a circle then phi(q) <= 4*phi(L), and phi(q)^2 >= q/2. So finitely many q are excluded.
    """
    r, x, y, z = quaternion(ball, word)
    half = atan2(sqrt(x * x + y * y + z * z), r) / (2 * pi)
    l = 4
    for k in (2 * ball.n, 2 * ball.m):
        l = l * k // gcd(l, k)
    bound = 4 * phi(l)
    return not any(phi(q) <= bound and abs(half * q - round(half * q)) < 1e-9
                   for q in range(1, 2 * bound * bound + 1))


def two_letter(n, m, square, i, j):
    """Formula for the angle of the path that repeats i clicks about x and j clicks about y."""
    ca, sa = map(float, axis(square))
    a, b = pi * i / n, pi * j / m
    # cotangents of the distances from the axis of the product to the two cap centres
    u = (ca * cos(a) + sin(a) * cos(b) / sin(b)) / sa
    v = (ca * cos(b) + sin(b) * cos(a) / sin(a)) / sa
    u, v = u / sqrt(1 + u * u), v / sqrt(1 + v * v)
    return degrees(acos(max(min(u, v), min(-u, -v))))


def best_word(ball, letters=6, start=89.9):
    """Smallest cap (degrees) that holds an endless repeated word of at most `letters` turns, or None.

    The centres of a repeated word lie on circles around the axis of its product. Infinite order
    makes them dense there. So the smallest cap is centred on that axis.
    """
    best, found = cos(radians(start)), None
    for size in range(2, letters + 1, 2):
        stack = [([ball.axes[1], ball.axes[0]], ball.turns[0][0], ())]
        while stack:
            points, g, word = stack.pop()
            kind = len(word) % 2
            if word and kind == 0:
                q = quaternion(ball, word)[1:]
                r = sqrt(dot(q, q))
                if r > 1e-9:
                    d = [dot(q, p) / r for p in points[:len(word)]]
                    c = max(min(d), -max(d))
                    if c > best + 1e-12 and infinite_order(ball, word):
                        best, found = c, word
            if len(word) == size:
                continue
            for k in range(1, (ball.n, ball.m)[kind]):
                h = mul(g, ball.turns[kind][k])
                new = points + [act(h, ball.axes[1 - kind])]
                if not witness(new, best * best + 1e-12):
                    stack.append((new, h, word + (k,)))
    return found and (degrees(acos(best)), found)


def witness(points, c2):
    """Two or three points, the last one included, with an average of squared length below c2.

    The point of a convex hull nearest to the origin is an average of at most three of the points
    when it is not the origin. So if no such average exists, one cap holds all the points.
    """
    v, last = points[-1], len(points) - 1
    d = [dot(v, p) for p in points[:-1]]
    for i, x in enumerate(d):
        if (1 + x) / 2 < c2:
            return (last, i), (0.5, 0.5)
    for i in range(last):
        for j in range(i):
            p, q, r = d[i], d[j], dot(points[i], points[j])
            # weights of the circumcentre: Gram matrix times weights is constant
            wv = (1 - r) * (1 + r - p - q)
            wi = (1 - q) * (1 + q - p - r)
            wj = (1 - p) * (1 + p - q - r)
            if min(wv, wi, wj) >= 0:
                s = wv + wi + wj
                if s > 1e-14:
                    wv, wi, wj = wv / s, wi / s, wj / s
                    if wv * wv + wi * wi + wj * wj + 2 * (wv * wi * p + wv * wj * q + wi * wj * r) < c2:
                        return (last, i, j), (wv, wi, wj)
    return None


def certify(ball, angle, most=20000, depth=80):
    """Search all paths in a cap of `angle` degrees. Returns (dead, paths tried, longest path).

    An endless set of reachable caps contains an endless path that never comes back to the same
    cap with the same pieces in it. So paths that come back are dropped.
    """
    c = cos(radians(angle))
    c2 = c * c
    exact_c, _ = dec_cos_sin(PI * D(repr(angle)) / 180)
    exact_c2 = exact_c * exact_c - D(10) ** -30
    x, y = ball.axes
    ex, ey = ball.exact_axes
    identity, exact_identity = ball.turns[0][0], ball.exact[0][0]

    def same(g, h, kind):
        """Do g and h give the same cap, in the same place up to clicks? Compared to 40 digits."""
        t = mul(tuple(zip(*g)), h)
        return any(all(abs(t[a][b] - r[a][b]) < D(10) ** -40 for a in range(3) for b in range(3))
                   for r in ball.exact[kind])
    first = witness([y, x], c2)
    if first:
        assert check(([ey, ex]), first, exact_c2)
        return True, 1, 1
    stack = [([y, x], [ey, ex], identity, exact_identity, 0, (exact_identity, exact_identity))]
    tried = longest = 0
    while stack:
        points, exact_points, g, eg, kind, caps = stack.pop()
        longest = max(longest, len(points))
        for k in range(1, (ball.n, ball.m)[kind]):
            tried += 1
            h = mul(g, ball.turns[kind][k])
            eh = mul(eg, ball.exact[kind][k])
            new = points + [act(h, ball.axes[1 - kind])]
            enew = exact_points + [act(eh, ball.exact_axes[1 - kind])]
            found = witness(new, c2)
            if found:
                assert check(enew, found, exact_c2), 'witness failed at 50 digits'
                continue
            # centres alternate between the two kinds, so caps of the new kind sit at every other place
            if any(dot(points[t], new[-1]) > 1 - 1e-12 and same(caps[t], eh, 1 - kind)
                   for t in range(len(points) - 2, -1, -2)):
                continue
            if len(new) >= depth or tried > most:
                return False, tried, len(new)
            stack.append((new, enew, h, eh, 1 - kind, caps + (eh,)))
    return True, tried, longest


def check(points, found, c2):
    """Check a witness with 50 digits."""
    index, weights = found
    weights = [D(repr(w)) for w in weights]
    total = sum(weights)
    if min(weights) < 0 or total <= 0:
        return False
    mean = [sum(w * points[i][k] for w, i in zip(weights, index)) / total for k in range(3)]
    return dot(mean, mean) < c2


def orbit(ball, p, angle, limit=20000):
    """Number of points that p reaches by cap turns, at most `limit`."""
    c = cos(radians(angle))

    def key(q):
        return tuple(round(t * 1e9) for t in q)
    seen, todo = {key(p)}, [p]
    while todo and len(seen) < limit:
        q = todo.pop()
        for kind in (0, 1):
            if dot(q, ball.axes[kind]) >= c:
                r = act(ball.turns[kind][1], q)
                if key(r) not in seen:
                    seen.add(key(r))
                    todo.append(r)
    return len(seen)


def near(p, spread):
    q = [t + random.gauss(0, 1) * spread for t in p]
    r = sqrt(dot(q, q))
    return tuple(t / r for t in q)


def spin_centre(ball, word):
    """Unit vector on the axis of the product of `word`, on the side of the caps."""
    q = quaternion(ball, word)[1:]
    r = sqrt(dot(q, q)) * (1 if dot(q, ball.axes[0]) > 0 else -1)
    return tuple(t / r for t in q)


def case(n, m, square, gap=1e-6):
    """Everything known about one pair of turns and one axis angle."""
    ball = Ball(n, m, square)
    size = finite_group(ball)
    if size:
        return {'kind': 'finite', 'size': size}
    if 2 in (n, m) and Q(square) <= 0:
        # a half turn puts three centres on one great circle around the middle of the ball
        return {'kind': 'never'}
    top = best_word(ball)
    if top:
        angle, word = top
        dead, tried, longest = certify(ball, angle - gap, most=40000)
        return {'kind': 'limit', 'angle': angle, 'word': word, 'dead': dead, 'tried': tried,
                'longest': longest}
    low = 0
    for angle in (80, 84, 86, 87, 88, 89, 89.9):
        if not certify(ball, angle, most=20000)[0]:
            break
        low = angle
    return {'kind': 'open', 'low': low}


ANGLES = [('1/2', '45'), ('1/3', '54.74'), ('1/4', '60'), ('1/5', '63.43'), ('1/9', '70.53'), ('0', '90'),
          ('-1/9', '109.47'), ('-1/5', '116.57'), ('-1/4', '120'), ('-1/3', '125.26'), ('-1/2', '135')]
PAIRS = [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (3, 6), (4, 4), (4, 5), (4, 6), (5, 5), (6, 6)]


def table():
    print('| Axes | ' + ' | '.join(f'1/{n}, 1/{m}' for n, m in PAIRS) + ' |')
    print('| ---: |' + ' ---: |' * len(PAIRS))
    for square, name in ANGLES:
        row = []
        for n, m in PAIRS:
            r = case(n, m, square)
            if r['kind'] == 'limit':
                row.append(f"{r['angle']:.2f}" + ('' if r['dead'] else '?') + '*' * (len(r['word']) > 2))
            else:
                row.append({'finite': 'F', 'never': 'N'}.get(r['kind']) or f">{r['low']}")
        print(f'| {name} | ' + ' | '.join(row) + ' |', flush=True)


if __name__ == '__main__':
    args = sys.argv[1:]
    if not args:
        table()
    elif args[0] == 'orbit':
        ball = Ball(int(args[1]), int(args[2]), args[3])
        top = best_word(ball)
        for angle in map(float, args[4:]):
            centre = spin_centre(ball, top[1])
            sizes = [orbit(ball, near(centre, radians(s)), angle) for s in (.001, .01, .1, 1, 10) for _ in range(200)]
            print(angle, max(sizes))
    else:
        print(case(int(args[0]), int(args[1]), args[2]))
