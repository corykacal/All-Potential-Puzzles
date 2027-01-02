"""One loose rigid part whose free motions have the shape of any finite two-dimensional complex.

Input: a group presentation (words in generators 1..s, inverses negative), which describes a connected
finite 2-complex up to homotopy.  Output: a planar floor plan, page directions and a finite list of
contact fields.  A field is a station s, a list of strict inequalities a.o > b in the displacement
o = q + w x s seen at that station, and an escape vector e that every inequality tolerates.
All arithmetic is exact.  Poses are 6-tuples (x, y, d, wx, wy, wz).
"""
from fractions import Fraction as F
from collections import namedtuple

Field = namedtuple("Field", "kind station ineqs escape")
Plan = namedtuple("Plan", "n m sets knots ears H L b nu beta top")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def subsets(gens, words):
    """Turn words into subsets of ears.  Every relator becomes an increasing product of distinct generators.

    Ears are numbered from 0.  Ear 2i stands for generator i+1 and ear 2i+1 for its inverse; every letter
    of every word gets one further ear."""
    sets, k = [], 2 * gens
    for i in range(gens):
        sets.append((2 * i, 2 * i + 1))
    for w in words:
        own = []
        for letter in w:
            i = abs(letter) - 1
            sets.append((2 * i + 1 if letter > 0 else 2 * i, k))
            own.append(k)
            k += 1
        sets.append(tuple(own))
    return k, sets


def plan(n, sets):
    """Floor plan for n ears and the relator subsets.  Page 0 (empty subset) is added in front."""
    sets = [()] + [tuple(sorted(s)) for s in sets]
    m = len(sets) - 1
    w = m + 1                                   # number of unit pieces in the shared arc of an ear
    knots, ears, x = [(F(0), F(0))], [], F(1)
    for p in range(n):
        ears.append((x, x + w))
        knots += [(x + j, F(-j * (j - 1))) for j in range(w + 1)]
        x += w + 1
    knots.append((x, F(0)))
    b = [(F(j), F(1 - j * j)) for j in range(m + 1)]
    nu = [(F(2 * j), F(1)) for j in range(m + 1)]
    beta = [(c[0] / (F(1, 2) + j * j), c[1] / (F(1, 2) + j * j)) for j, c in enumerate(nu)]
    return Plan(n, m, sets, knots, ears, F(m * (m + 1) + 2), F(1, 2), b, nu, beta, F(1))


# ---------------------------------------------------------------- planar covers by open convex sets
def piece(P, i):
    (x0, y0), (x1, y1) = P.knots[i], P.knots[i + 1]
    k = (y1 - y0) / (x1 - x0)
    return k, y0 - k * x0                       # y = k x + c on slab i


def above(P, i):                                # y - k x > c
    k, c = piece(P, i)
    return ((-k, F(1)), c)


def below(P, i):
    k, c = piece(P, i)
    return ((k, F(-1)), -c)


def strip(a, b):
    return [((F(1), F(0)), a), ((F(-1), F(0)), -b)]


def ear_of(P, i):
    x = P.knots[i][0]
    for p, (a, c) in enumerate(P.ears):
        if a <= x and P.knots[i + 1][0] <= c:
            return p
    return None


def runs(P, filled):
    """maximal runs of consecutive slabs that do not lie under an ear of `filled`"""
    out, cur = [], []
    for i in range(len(P.knots) - 1):
        if ear_of(P, i) in filled and ear_of(P, i) is not None:
            if cur:
                out.append(cur)
            cur = []
        else:
            cur.append(i)
    if cur:
        out.append(cur)
    return out


def outside(P, filled):
    """open convex sets whose union is the complement of T_0 with the ears in `filled` attached"""
    X = P.knots[-1][0]
    U = [[((F(0), F(-1)), P.H)], [((F(-1), F(0)), F(0))], [((F(1), F(0)), X)], [((F(0), F(1)), P.top)]]
    last = len(P.knots) - 2
    for run in runs(P, filled):
        for i in run:                           # the two end slabs extend to infinity
            lo = [] if i == 0 else [((F(1), F(0)), P.knots[i][0])]
            hi = [] if i == last else [((F(-1), F(0)), -P.knots[i + 1][0])]
            U.append(lo + hi + [above(P, i)])
        for i, j in zip(run, run[1:]):
            U.append(strip(P.knots[i][0], P.knots[j + 1][0]) + [above(P, i), above(P, j)])
    return U


def inside_centre(P):
    U, floor = [], ((F(0), F(1)), -P.H)
    N = len(P.knots) - 1
    for i in range(N):
        U.append(strip(P.knots[i][0], P.knots[i + 1][0]) + [below(P, i), floor])
    for i in range(N - 1):
        U.append(strip(P.knots[i][0], P.knots[i + 2][0]) + [below(P, i), below(P, i + 1), floor])
    return U


def inside_ear(P, p):
    U, roof = [], ((F(0), F(-1)), -P.top)
    I = [i for i in range(len(P.knots) - 1) if ear_of(P, i) == p]
    for i in I:
        U.append(strip(P.knots[i][0], P.knots[i + 1][0]) + [above(P, i), roof])
    for i, j in zip(I, I[1:]):
        U.append(strip(P.knots[i][0], P.knots[j + 1][0]) + [above(P, i), above(P, j), roof])
    return U


# ---------------------------------------------------------------- the contact fields
def solve3(M, r):
    d = det3(M)
    return tuple(det3([[r[i] if k == j else M[i][k] for k in range(3)] for i in range(3)]) / d for j in range(3))


def det3(M):
    a, b, c = M
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def pull(ineqs, M):
    """inequalities a.z > c in z = M o become inequalities in o"""
    return [(tuple(sum(a[i] * M[i][k] for i in range(3)) for k in range(3)), c) for a, c in ineqs]


def fields(P):
    out, zero, one = [], F(0), F(1)
    # T5: the sixth coordinate is tied to y by wz = -L y
    s = (1 / P.L, zero, zero)
    out.append(Field("tie", s, [((zero, one, zero), zero)], (zero, one, zero)))
    out.append(Field("tie", s, [((zero, -one, zero), zero)], (zero, -one, zero)))
    # T1: (Y, d) lies on one of the segments from 0 to (b_j, 1)
    s, m = (zero, zero, one), P.m
    out.append(Field("page", s, [((zero, zero, -one), zero)], (zero, zero, -one)))
    out.append(Field("page", s, [((zero, zero, one), one)], (zero, zero, one)))
    for phi in ((one, zero), (-one, one), (-one, -one)):
        M = 1 + max(dot(phi, c) for c in P.b)
        out.append(Field("page", s, [((phi[0], phi[1], -M), zero)], (phi[0], phi[1], zero)))
    cone = [[((-one, zero), zero)], [((one, zero), F(m))]]
    for j in range(m):
        cone.append(strip(F(j), F(j + 1)))
    for j in range(m + 1):
        for sign in (one, -one):
            cone.append(strip(F(j - 1), F(j + 1)) + [((zero, sign), sign * P.b[j][1])])
    for U in cone:                              # a.(Y/d) > c becomes a.Y - c d > 0
        y = point_in(U)
        out.append(Field("page", s, [((a[0], a[1], -c), zero) for a, c in U] + [((zero, zero, one), zero)],
                         (y[0], y[1], one)))
    # T2: the floor plan, and everything outside it, at the station 0
    s = (zero, zero, zero)
    down = (zero, zero, -one)
    for U in inside_centre(P) + [u for p in range(P.n) for u in inside_ear(P, p)]:
        out.append(Field("floor", s, [((a[0], a[1], zero), c) for a, c in U] + [((zero, zero, -one), -one)], down))
    for U in outside(P, set(range(P.n))):
        out.append(Field("rim", s, [((a[0], a[1], zero), c) for a, c in U], down))
    # T3: on page j the point X stays in the disc of page j
    for j in range(m + 1):
        a, b = P.beta[j]
        # o = (x + L b y, (1 - L a) y, d + beta.X - beta.Y); recover x, y, h = d - beta.Y
        k = 1 - P.L * a
        M = ((one, -P.L * b / k, zero), (zero, 1 / k, zero), (-a, (a * P.L * b - b) / k, one))
        esc = solve3(M, (zero, zero, -one))
        for U in outside(P, set(P.sets[j])):
            ine = [((n[0], n[1], zero), c) for n, c in U] + [((zero, zero, -one), zero)]
            out.append(Field(("disc", j), (a, b, zero), pull(ine, M), esc))
    # T4: one small window in the wall between T_0 and each ear of page j
    for j in range(1, m + 1):
        for p in P.sets[j]:
            out.append(window(P, j, p)[0])
    return out


def window(P, j, p, scale=F(1, 1)):
    """the prism that opens the wall of ear p on page j, with its centre (X*, d*)"""
    one, zero = F(1), F(0)
    a = P.ears[p][0]
    X = (a + j + F(1, 2), F(-j * (j - 1)) - j)          # midpoint of the edge with normal nu_j
    d = F(1, 2)
    nn = dot(P.nu[j], P.nu[j])
    far = max(dot((c[0] - P.b[j][0], c[1] - P.b[j][1]), (c[0] - P.b[j][0], c[1] - P.b[j][1])) for c in P.b)
    mu = F(1, 8) / (1 + far) * scale                     # |mu (b_k - b_j)| <= 1/8
    eta = F(1, 8) / nn * scale                           # |eta nu_j| <= 1/8
    r = min(mu, eta) / (16 * (1 + abs(P.nu[j][0])))
    eps = r
    tau = (eta * P.nu[j][0], eta * P.nu[j][1])
    sl = (tau[0] - mu * P.b[j][0], tau[1] - mu * P.b[j][1])
    Z = (X[0] - mu * d * P.b[j][0], X[1] - mu * d * P.b[j][1])
    ine = [((zero, zero, -one), -(d + eps))]
    for g in ((one, zero), (-one, zero), (zero, one), (zero, -one)):   # |Z - Z* - sl (d - d*)| < r
        g_sl, g_Z = g[0] * sl[0] + g[1] * sl[1], g[0] * Z[0] + g[1] * Z[1]
        ine.append(((-g[0], -g[1], g_sl), g_sl * d - g_Z - r))
    c = mu / (mu - 1)
    M = ((1 - mu, zero, zero), (zero, 1 - mu, zero), (zero, zero, one))      # Z = (1 - mu) o
    esc = solve3(M, (-sl[0], -sl[1], -one))
    return Field(("window", j, p), (zero, zero, c), pull(ine, M), esc), X, d


def point_in(U):
    """a rational point of a nonempty open convex planar set given by strict inequalities"""
    big = F(10 ** 6)
    poly = [(-big, -big), (big, -big), (big, big), (-big, big)]
    for a, c in U:
        poly = clip(poly, a, c)
    n = len(poly)
    y = (sum(p[0] for p in poly) / n, sum(p[1] for p in poly) / n)
    assert all(dot(a, y) > c for a, c in U)
    return y


def clip(poly, a, c):
    out = []
    for p, q in zip(poly, poly[1:] + poly[:1]):
        u, v = dot(a, p) - c, dot(a, q) - c
        if u >= 0:
            out.append(p)
        if (u > 0 > v) or (u < 0 < v):
            t = u / (u - v)
            out.append(tuple(x + t * (y - x) for x, y in zip(p, q)))
    return out


# ---------------------------------------------------------------- poses
def pose(P, X, Y, d, wz=None):
    (x, y), (u, v) = X, Y
    return (x, y, d, y - v, u - x, -P.L * y if wz is None else wz)


def seen(xi, s):
    x, y, d, p, q, r = xi
    return (x + q * s[2] - r * s[1], y + r * s[0] - p * s[2], d + p * s[1] - q * s[0])


def blocked(f, xi):
    o = seen(xi, f.station)
    return all(dot(a, o) > c for a, c in f.ineqs)


def graph_segments(P):
    """the floor graph G as closed segments"""
    seg = [(p, q) for p, q in zip(P.knots, P.knots[1:])]
    X = P.knots[-1][0]
    seg += [((F(0), F(0)), (F(0), -P.H)), ((F(0), -P.H), (X, -P.H)), ((X, -P.H), (X, F(0)))]
    for a, c in P.ears:
        y = [q[1] for q in P.knots if q[0] == c][0]
        seg += [((a, F(0)), (a, P.top)), ((a, P.top), (c, P.top)), ((c, P.top), (c, y))]
    return seg


def height(P, x):
    for (x0, y0), (x1, y1) in zip(P.knots, P.knots[1:]):
        if x0 <= x <= x1:
            return y0 + (y1 - y0) * (x - x0) / (x1 - x0)


def in_disc(P, j, X):
    """is X in the closed disc of page j"""
    x, y = X
    if not (0 <= x <= P.knots[-1][0] and -P.H <= y <= P.top):
        return False
    return y <= height(P, x) or any(P.ears[p][0] <= x <= P.ears[p][1] for p in P.sets[j])


def on_graph(P, X):
    for p, q in graph_segments(P):
        cr = (q[0] - p[0]) * (X[1] - p[1]) - (q[1] - p[1]) * (X[0] - p[0])
        t = (q[0] - p[0]) * (X[0] - p[0]) + (q[1] - p[1]) * (X[1] - p[1])
        if cr == 0 and 0 <= t <= (q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2:
            return True
    return False


def in_core(P, X, Y, d, windows=True):
    """direct definition of the exact space of positions, independent of the fields"""
    if not 0 <= d <= 1:
        return False
    if d == 0:
        return Y == (0, 0) and on_graph(P, X)
    for j in range(P.m + 1):
        if Y == (d * P.b[j][0], d * P.b[j][1]):
            if not in_disc(P, j, X):
                return False
            if d == 1:
                return True
            if not on_graph(P, X):
                return False
            return not (windows and j and any(in_window(P, j, p, X, d) for p in P.sets[j]))
    return False


def in_window(P, j, p, X, d):
    """the open disc removed from the wall of ear p on page j"""
    f, C, dc = window(P, j, p)
    nn = dot(P.nu[j], P.nu[j])
    far = max(dot((c[0] - P.b[j][0], c[1] - P.b[j][1]), (c[0] - P.b[j][0], c[1] - P.b[j][1])) for c in P.b)
    mu, eta = F(1, 8) / (1 + far), F(1, 8) / nn
    r = min(mu, eta) / (16 * (1 + abs(P.nu[j][0])))
    return d < dc + r and all(abs(X[i] - C[i] + (dc - d) * eta * P.nu[j][i]) < r for i in (0, 1))
