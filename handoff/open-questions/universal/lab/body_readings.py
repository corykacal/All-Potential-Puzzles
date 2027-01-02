"""Checks for research/universal/body_readings.md: readings of closed manifolds by free bodies.

python3 -B lab/body_readings.py
Floating-point samples except where a check says exact. They support the proofs and do not replace them.
"""
from fractions import Fraction
from itertools import combinations

import numpy as np

E = np.eye(3)


def hat(w):
    return np.array([[0, -w[2], w[1]], [w[2], 0, -w[0]], [-w[1], w[0], 0]])


def turn(axis, angle):
    k = hat(axis)
    return np.eye(3)+np.sin(angle)*k+(1-np.cos(angle))*k@k


def exp(x):
    """Exponential of a screw (w,v) as a pair (rotation, translation)."""
    w, v = x[:3], x[3:]
    a = np.linalg.norm(w)
    k = hat(w)
    if a < 1e-4:
        return np.eye(3)+k+k@k/2+k@k@k/6, v+k@v/2+k@k@v/6+k@k@k@v/24
    r = np.eye(3)+np.sin(a)/a*k+(1-np.cos(a))/a**2*k@k
    return r, v+(1-np.cos(a))/a**2*k@v+(a-np.sin(a))/a**3*k@k@v


def log(g):
    """Inverse of exp for rotations by less than a half turn."""
    r, t = g
    s = np.array([r[2, 1]-r[1, 2], r[0, 2]-r[2, 0], r[1, 0]-r[0, 1]])/2
    n, c = np.linalg.norm(s), (np.trace(r)-1)/2
    a = np.arctan2(n, c)
    w = s*(1+a*a/6 if a < 1e-4 else a/n)
    k = hat(w)
    q = 1/12 if a < 1e-4 else 1/a**2-(1+np.cos(a))/(2*a*np.sin(a))
    return np.concatenate([w, t-k@t/2+q*k@k@t])


def times(g, h):
    return [(a@c, a@d+b) for (a, b), (c, d) in zip(g, h)]


def inverse(g):
    return [(a.T, -a.T@b) for a, b in g]


def screws(g):
    """Coordinates of a list of poses near the identity."""
    return np.concatenate([log(x) for x in g])


def poses(x):
    return [exp(y) for y in x.reshape(-1, 6)]


def unit(rng, n):
    x = rng.normal(size=n)
    return x/np.linalg.norm(x)


# ---------------------------------------------------------------- the two kinds of explicit device

def conjugate(x):
    h = len(x)//2
    return x[:] if h == 0 else conjugate(x[:h])+[-t for t in x[h:]]


def product(x, y):
    """Cayley-Dickson product, exact for integers."""
    h = len(x)//2
    if h == 0:
        return [x[0]*y[0]]
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    return ([u-v for u, v in zip(product(a, c), product(conjugate(d), b))] +
            [u+v for u, v in zip(product(d, a), product(b, conjugate(c)))])


def fields(x):
    n = len(x)
    return [product(x, [int(k == a) for k in range(n)]) for a in range(1, n)]


class Sphere:
    """S^3 or S^7 with one body for each pair i<j. Body (i,j) shows x_i dx_j - x_j dx_i."""

    def __init__(self, n):
        self.n, self.pairs = n, list(combinations(range(n), 2))
        self.bodies, self.fiber = len(self.pairs), 0
        self.rule = np.zeros((n-1, 6*self.bodies))
        for m, (i, j) in enumerate(self.pairs):
            probe = [0]*n
            probe[i] = 1
            for a, f in enumerate(fields(probe)):
                self.rule[a, 6*m+3] = f[j]
        self.symmetry = np.zeros((0, 6*self.bodies))

    def sample(self, rng):
        return unit(rng, self.n)

    def step(self, p, rng=None, d=None):
        q = p+(rng.normal(size=self.n) if d is None else d)
        return q/np.linalg.norm(q)

    def tangent(self, p):
        return list(np.linalg.svd(p[None])[2][1:])

    def pose(self, x):
        out = []
        for i, j in self.pairs:
            u = np.array([x[i]/2, -x[j]/2, np.sqrt(1-(x[i]**2+x[j]**2)/4)])
            v = np.cross(E[1], u)
            v /= np.linalg.norm(v)
            out.append((np.stack([u, v, np.cross(u, v)], 1), np.array([2*x[j], 2*x[i], 0])))
        return out

    def expected(self, x, d):
        return np.array(fields(list(x)))@d

    def reading(self, p):
        return p


class TwoAndFour:
    """S^2 x S^4. A point of the pose bundle is a rotation R with R e_3 = y and a point z of S^4.
    The bodies with the factor R share a turning symmetry about their third axis."""

    def __init__(self):
        self.copies = [(i, k, s) for i in range(5) for k in range(3) for s in (1, -1)]
        self.bodies = 3+len(self.copies)
        self.rule = np.zeros((6, 6*self.bodies))
        self.rule[0, 3] = 1
        for i in range(5):
            self.rule[1+i, 4] = -1
            self.rule[1+i, 6*(1+i//3)+3+i % 3] = 1
        for m, (i, k, s) in enumerate(self.copies):
            self.rule[1+i, 6*(3+m)+4] = .5
        self.symmetry = np.zeros((1, 6*self.bodies))
        self.symmetry[0, 2] = 1
        self.symmetry[0, [6*(3+m)+2 for m in range(len(self.copies))]] = 1

    def sample(self, rng):
        return turn(unit(rng, 3), rng.uniform(0, np.pi))@turn(E[2], rng.uniform(0, 6)), unit(rng, 5)

    def tangent(self, p):
        return [(w, np.zeros(5)) for w in E]+[(np.zeros(3), v) for v in np.linalg.svd(p[1][None])[2][1:]]

    def step(self, p, rng=None, d=None):
        w, v = (rng.normal(size=3), rng.normal(size=5)) if d is None else d
        z = p[1]+v
        return p[0]@exp(np.concatenate([w, np.zeros(3)]))[0], z/np.linalg.norm(z)

    def pose(self, p):
        r, z = p
        y = r[:, 2]
        out = [(r, y), (np.eye(3), z[:3]), (np.eye(3), np.array([z[3], z[4], 0]))]
        return out+[(turn(E[k], s*np.arccos(z[i]/2))@r, y) for i, k, s in self.copies]

    def expected(self, p, d):
        r, z = p
        dy = r@np.cross(d[0], E[2])
        return np.concatenate([[r[:, 0]@dy], z*(r[:, 1]@dy)+d[1]])

    def reading(self, p):
        return np.concatenate([p[0][:, 2], p[1]])


def check_rates(device, rng, trials=200, h=1e-5):
    """The constant linear rule applied to the body velocities is the frame of the note."""
    worst, small = 0, 9
    for _ in range(trials):
        p = device.sample(rng)
        back = inverse(device.pose(p))
        rows, want = [], []
        for d in device.tangent(p):
            plus = device.step(p, d=tuple(h*np.array(x) for x in d) if isinstance(d, tuple) else h*d)
            minus = device.step(p, d=tuple(-h*np.array(x) for x in d) if isinstance(d, tuple) else -h*d)
            v = (screws(times(back, device.pose(plus)))-screws(times(back, device.pose(minus))))/(2*h)
            rows.append(device.rule@v)
            want.append(device.expected(p, d))
        rows, want = np.array(rows), np.array(want)
        worst = max(worst, abs(rows-want).max())
        small = min(small, np.sort(np.linalg.svd(rows)[1])[::-1][device.rule.shape[0]-1])
    assert worst < 1e-5 and small > .1, (worst, small)
    return worst, small


def read(device, pose, guess, rounds=30):
    """Find the point p of the pose bundle with p^{-1} pose in the small disc, by Newton's method.
    It gets no information about the hidden displacement."""
    rule = np.concatenate([device.rule, device.symmetry])
    p = guess
    for _ in range(rounds):
        f = lambda q: rule@screws(times(inverse(device.pose(q)), pose))
        value = f(p)
        if np.abs(value).max() < 1e-12:
            break
        basis = device.tangent(p)
        h = 1e-6
        scale = lambda d, s: tuple(s*x for x in d) if isinstance(d, tuple) else s*d
        jac = np.stack([(f(device.step(p, d=scale(d, h)))-f(device.step(p, d=scale(d, -h))))/(2*h)
                        for d in basis], 1)
        c = np.linalg.lstsq(jac, -value, rcond=None)[0]
        if isinstance(basis[0], tuple):
            d = tuple(sum(a*b[i] for a, b in zip(c, basis)) for i in range(2))
        else:
            d = sum(a*b for a, b in zip(c, basis))
        p = device.step(p, d=d)
    assert np.abs(f(p)).max() < 1e-9
    return p


def check_tracking(device, rng, trials=12, size=.02):
    """One command, computed from the request alone, moves several hidden poses, and the reading
    found from each final pose agrees with the request."""
    rule = np.concatenate([device.rule, device.symmetry])
    null = np.linalg.svd(rule)[2][len(rule):]
    worst = 0
    for _ in range(trials):
        start = device.sample(rng)
        end = device.step(start, rng)
        command = times(device.pose(end), inverse(device.pose(start)))
        for _ in range(3):
            hidden = null.T@rng.normal(size=len(null))
            hidden *= size/np.linalg.norm(hidden)
            spin = poses(rng.uniform(-3, 3)*device.symmetry[0]) if len(device.symmetry) else None
            first = device.pose(start) if spin is None else times(device.pose(start), spin)
            final = times(command, times(first, poses(hidden)))
            guess = end if spin is None else (end[0]@spin[0][0], end[1])
            near = device.step(guess, d=tuple(.01*x for x in (rng.normal(size=3), rng.normal(size=5)))
                               if spin is not None else .01*rng.normal(size=device.n))
            p = read(device, final, near)
            worst = max(worst, abs(device.reading(p)-device.reading(end)).max())
    assert worst < 1e-6, worst
    return worst


# ---------------------------------------------------------------- exact checks

def bracket(a, b):
    """Lie bracket for n bodies, screws (w,v) in a row, exact."""
    out = []
    cross = lambda x, y: [x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2], x[0]*y[1]-x[1]*y[0]]
    for i in range(0, len(a), 6):
        w, v, x, y = a[i:i+3], a[i+3:i+6], b[i:i+3], b[i+3:i+6]
        out += cross(w, x)+[s+t for s, t in zip(cross(w, y), cross(v, x))]
    return out


def reduce(rows, v):
    v = [Fraction(x) for x in v]
    for lead, r in rows:
        if v[lead]:
            c = v[lead]
            v = [a-c*b for a, b in zip(v, r)]
    return v


def generated(vectors):
    """Dimension of the Lie algebra generated by the vectors, in exact arithmetic."""
    rows, queue, kept = [], [list(v) for v in vectors], []
    while queue:
        v = queue.pop()
        r = reduce(rows, v)
        lead = next((i for i, x in enumerate(r) if x), None)
        if lead is None:
            continue
        r = [x/r[lead] for x in r]
        rows.append((lead, r))
        kept.append(r)
        queue += [bracket(r, k) for k in kept]
    return len(rows)


def check_planes():
    """The plane fields used in the note generate all free motions, and the integrable one does not."""
    found = {}
    for n in (1, 2, 3, 4):
        turns = [x for k in range(n) for x in (k+1, 0, 0, 0, 0, 0)]
        drills = [0, 1, 0, 0, 1, 0]*n
        found[n] = generated([turns, drills])
        assert found[n] == 6*n
    zero = [0]*6
    first = [[0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, -1, 0, 0], [0, 1, 0, 0, -1, 0]]
    second = [[int(i == j) for i in range(6)] for j in range(5)]
    assert generated([v+zero for v in first]+[zero+v for v in second]) == 12
    assert generated([[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]) == 3
    return found


def check_frames(rng):
    for n in (4, 8):
        for _ in range(50):
            x = [int(t) for t in rng.integers(-9, 10, n)]
            f = fields(x)+[x]
            size = sum(t*t for t in x)
            for a in range(n):
                for b in range(n):
                    assert sum(s*t for s, t in zip(f[a], f[b])) == (size if a == b else 0)
    return True


def check_four():
    """a K3 surfaces and b copies of S^2 x S^2: the two numbers c_2 are even exactly for a+b odd."""
    for a in range(6):
        for b in range(6):
            sign, euler = -16*a, 2+22*a+2*b
            even = all((3*sign+s*2*euler) % 8 == 0 for s in (1, -1))
            assert even == ((a+b) % 2 == 1) == (euler % 4 == 0)
    return True


def main():
    rng = np.random.default_rng(1)
    print('frames from quaternions and octonions, exact:', check_frames(rng))
    print('Lie algebra generated by two screws, exact:', check_planes())
    print('even characteristic numbers, exact:', check_four())
    for name, device in (('S^3', Sphere(4)), ('S^7', Sphere(8)), ('S^2 x S^4', TwoAndFour())):
        a, b = check_rates(device, rng, 200 if device.bodies < 10 else 40)
        c = check_tracking(device, rng, 12 if device.bodies < 10 else 4)
        print(f'{name} with {device.bodies} bodies: rate error {a:.1e}, '
              f'least singular value {b:.3f}, tracking error {c:.1e}')


if __name__ == '__main__':
    main()
