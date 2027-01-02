"""Play the box of plates and rods with parts that may turn freely in space.

The box is the one of proofs/PlatesOnRods.lean. Every part is a union of boxes, trimmed by e on all
sides. A part may take every pose in SE(3). The program moves one part at a time along random screws
and slides until it touches something. After every small step it looks at all plates and checks

  claim    every rule has a plate that is less than 1/3 of a cell away from the end that the rule
           names (Step 3 in research/universal/free_motion_box.md)
  plates   the largest entry off the diagonal of a plate rotation, which should be at most 6 e
  rods     the largest tilt of a rod, which should be at most 9 e, and the largest roll, which should
           be at most 21 degrees

The last two bounds are proved for e at most 1/(400 D) with D = 8 M + 3 N + 9. Larger gaps are tried
to see when the claim really fails. This is sampling. It cannot prove the theorem. It can find an
error in it.

  python3 free_motion_box.py               short run
  python3 free_motion_box.py --gap 0.05 --steps 20000 --seed 3
"""
import argparse
import itertools
import math

import numpy as np

CHOICES = ((0, True), (1, True), (2, True))


def maximal_boxes(cells):
    """All maximal boxes of a finite set of unit cells in Z^3, as rows (lo, hi)."""
    cells = set(cells)
    found = set()
    for start in cells:
        # grow in every order of the six directions, which reaches every shape we need
        for order in itertools.permutations(range(3)):
            for signs in itertools.product((0, 1), repeat=3):
                lo, hi = list(start), [c + 1 for c in start]
                for axis, sign in [(a, s) for a in order for s in (signs[a], 1 - signs[a])]:
                    while True:
                        l, h = lo[:], hi[:]
                        if sign:
                            l[axis], h[axis] = hi[axis], hi[axis] + 1
                        else:
                            l[axis], h[axis] = lo[axis] - 1, lo[axis]
                        if all(c in cells for c in itertools.product(*map(range, l, h))):
                            lo[axis], hi[axis] = min(lo[axis], l[axis]), max(hi[axis], h[axis])
                        else:
                            break
                found.add((tuple(lo), tuple(hi)))
    return np.array(sorted(found), float)


def merged_boxes(cells):
    """A partition of a set of cells into boxes."""
    left, out = set(cells), []
    while left:
        lo = min(left)
        hi = [c + 1 for c in lo]
        for axis in (2, 0, 1):
            while True:
                l, h = list(lo), hi[:]
                l[axis], h[axis] = hi[axis], hi[axis] + 1
                if all(c in left for c in itertools.product(*map(range, l, h))):
                    hi[axis] += 1
                else:
                    break
        left -= set(itertools.product(*map(range, lo, hi)))
        out.append((lo, tuple(hi)))
    return np.array(out, float)


class Box:
    """The shapes of `Plan.hollow`, `Plan.plate`, `Plan.rod` for a list of rules on N plates."""

    def __init__(self, N, rules):
        self.N, self.M, self.rules = N, len(rules), [list(c) for c in rules]
        M = self.M
        self.D = 8 * M + 3 * N + 9
        xs, ys, zs = range(-2 - N, 8 * M + 3), range(-3 - M, 3 * N + M + 4), range(-3, N + 6)
        every = list(itertools.product(xs, ys, zs))
        self.walls = [c for c in every if not self.hollow(*c)]
        self.plates = [[c for c in every if self.plate(i, *c)] for i in range(N)]
        self.rods = [[c for c in every if self.rod(r, *c)] for r in range(M)]

    def choice(self, r, k):
        c = self.rules[r]
        return (c + c + c)[k]

    def window(self, x, z):
        return 0 <= x < 8 * self.M and 2 <= x % 8 <= 3 and 0 <= z <= 1

    def hollow(self, x, y, z):
        N, M = self.N, self.M
        return ((0 <= y < 3 * N and y % 3 != 0 and -1 - y // 3 <= x <= 8 * M
                 and -1 <= z <= 3 + N - y // 3)
                or (0 <= y <= 3 * N and y % 3 == 0 and self.window(x, z))
                or (y in (-1, 3 * N + 1) and 0 <= x < 8 * M and 2 <= x % 8 <= 5 and 0 <= z <= 1)
                or (y <= -2 and -1 - x // 8 <= y and self.window(x, z))
                or (3 * N + 2 <= y <= 3 * N + M - x // 8 and self.window(x, z)))

    def rod(self, r, x, y, z):
        N, M = self.N, self.M
        u = x - 8 * r
        arm = any(y == 3 * i + (1 if b else 2) for i, b in self.rules[r])
        return z == 0 and ((u == 2 and -1 - r <= y <= 3 * N + M - r)
                           or (y in (-1, 3 * N + 1) and u in (3, 4))
                           or (arm and u in (0, 1, 3, 4)))

    def plate(self, i, x, y, z):
        if not (y == 3 * i + 1 and -1 - i <= x <= 8 * self.M and -1 <= z <= 3 + self.N - i):
            return False
        if x < 0 or x == 8 * self.M or z == -1 or z >= 2 or x % 8 >= 6:
            return True
        r, u = x // 8, x % 8
        stop = [self.choice(r, k)[0] == i for k in range(3)]
        return ((not any(stop) and (u <= 1 or u >= 4)) or (u == 0 and z == 0 and stop[0])
                or (u == 5 and z == 0 and stop[1]) or (u in (0, 5) and z == 1 and stop[2]))


def turn(w):
    """Rotation by the vector w."""
    a = np.linalg.norm(w)
    if a < 1e-15:
        return np.eye(3)
    k = w / a
    K = np.array([[0, -k[2], k[1]], [k[2], 0, -k[0]], [-k[1], k[0], 0]])
    return np.eye(3) + math.sin(a) * K + (1 - math.cos(a)) * K @ K


def overlap(RA, cA, hA, RB, cB, hB, tol=1e-10):
    """True if some box of the first list and some box of the second list share interior points.
    All boxes of one list have the same rotation. Separating axes, all pairs at once."""
    C = RA.T @ RB
    t = (cB[None] - cA[:, None]) @ RA            # in the frame of A
    A = np.abs(C)
    sep = np.abs(t) - hA[:, None] - (hB @ A.T)[None]
    apart = (sep > -tol).any(-1)
    s = t @ C
    sep = np.abs(s) - (hA @ A)[:, None] - hB[None]
    apart |= (sep > -tol).any(-1)
    if apart.all():
        return False
    for i in range(3):
        i1, i2 = (i + 1) % 3, (i + 2) % 3
        for j in range(3):
            j1, j2 = (j + 1) % 3, (j + 2) % 3
            size = math.sqrt(max(0.0, 1 - C[i, j] ** 2))
            if size < 1e-9:
                continue
            dist = np.abs(t[..., i2] * C[i1, j] - t[..., i1] * C[i2, j])
            ra = hA[:, i1] * A[i2, j] + hA[:, i2] * A[i1, j]
            rb = hB[:, j1] * A[i, j2] + hB[:, j2] * A[i, j1]
            apart |= dist - ra[:, None] - rb[None] > -tol * size
    return not apart.all()


class World:
    def __init__(self, box, e, start, rng):
        self.box, self.e, self.rng = box, e, rng
        w = merged_boxes(box.walls)
        self.wall_c, self.wall_h = w.mean(1), (w[:, 1] - w[:, 0]) / 2
        self.names, self.c, self.h, self.mid = [], [], [], []
        for kind, parts in (('plate', box.plates), ('rod', box.rods)):
            for n, cells in enumerate(parts):
                b = maximal_boxes(cells)
                mid = (b[:, 0].min(0) + b[:, 1].max(0)) / 2
                self.names.append((kind, n))
                self.c.append(b.mean(1) - mid)
                self.h.append((b[:, 1] - b[:, 0]) / 2 - e)
                self.mid.append(mid)
        self.R = [np.eye(3) for _ in self.names]
        self.t = [np.array(s, float) for s in start]
        for p in range(len(self.names)):
            assert self.free(p, self.R[p], self.t[p]), ('bad start', self.names[p])

    def free(self, p, R, t):
        c = self.c[p] @ R.T + self.mid[p] + t
        if overlap(R, c, self.h[p], np.eye(3), self.wall_c, self.wall_h):
            return False
        for q in range(len(self.names)):
            if q != p and self.names[p][0] != self.names[q][0]:
                cq = self.c[q] @ self.R[q].T + self.mid[q] + self.t[q]
                if overlap(R, c, self.h[p], self.R[q], cq, self.h[q]):
                    return False
        return True

    def settled(self):
        """Every rule has a plate less than 1/3 away from its named end."""
        y = [self.t[i][1] for i in range(self.box.N)]
        return all(any(abs(y[i] - b) < 1 / 3 for i, b in c) for c in self.box.rules)

    def ride(self, watch):
        """Move one part along one random screw until it is stopped."""
        rng, p = self.rng, self.rng.integers(len(self.names))
        kind = self.names[p][0]
        e = self.e
        size = np.abs(self.c[p]).max() + 1
        w, v = np.zeros(3), np.zeros(3)
        style = rng.random()
        if kind == 'plate':
            if style < 0.6:
                v[1] = rng.choice((-1, 1)) * 0.04
            else:
                w, v = rng.normal(size=3) * e / size, rng.normal(size=3) * e
        else:
            if style < 0.45:
                v[rng.choice((0, 2))] = rng.choice((-1, 1)) * 0.04
            elif style < 0.7:
                w[1] = rng.choice((-1, 1)) * 0.01
                v[[0, 2]] = rng.normal(size=2) * 0.01
            elif style < 0.85:
                v[[0, 2]] = rng.normal(size=2) * 0.03
            else:
                w, v = rng.normal(size=3) * e / size, rng.normal(size=3) * e
        Q = turn(w)
        for _ in range(rng.integers(1, 40)):
            R, t = Q @ self.R[p], self.t[p] + v
            if not self.free(p, R, t):
                w, v, Q = w / 4, v / 4, turn(w / 4)
                R, t = Q @ self.R[p], self.t[p] + v
                if not self.free(p, R, t):
                    return
            self.R[p], self.t[p] = R, t
            watch(self, p)


def run(N, rules, start, e, steps, seed):
    box, seen = Box(N, rules), {'plate': 0.0, 'tilt': 0.0, 'roll': 0.0, 'bad': 0, 'poses': 0}
    world = World(box, e, start, np.random.default_rng(seed))
    labels = [int(s[1]) for s in start[:N]]
    shown = {tuple(labels)}

    def watch(w, p):
        seen['poses'] += 1
        R = w.R[p]
        if w.names[p][0] == 'plate':
            seen['plate'] = max(seen['plate'], np.abs(R - np.diag(np.diag(R))).max())
            y = w.t[p][1]
            if y >= 2 / 3:
                labels[p] = 1
            elif y <= 1 / 3:
                labels[p] = 0
            shown.add(tuple(labels))
        else:
            n = R[:, 1]
            seen['tilt'] = max(seen['tilt'], math.hypot(n[0], n[2]))
            seen['roll'] = max(seen['roll'], abs(math.degrees(math.atan2(R[0, 2], R[0, 0]))))
        seen['bad'] += not w.settled()

    for _ in range(steps):
        world.ride(watch)
        if seen['bad']:
            break
    return box, seen, shown


def planar_margin(grid=60):
    """Step 3 in the plane. Lay a bar of 5 by 1 into a hole of 6 by 2 and ask how deep the centres of
    its discs must enter the four corner squares. Returns the least distance, over all placements of
    the middle line of length 4, by which an end leaves the rectangle [1.2, 4.8] x [0.41, 1.59]."""
    worst = 9.0
    for a in np.linspace(0, math.pi, 8 * grid, endpoint=False):
        d = 2 * np.array([math.cos(a), math.sin(a)])
        # the best centre of the line is the centre of the rectangle
        out = max(abs(d[0]) - 1.8, abs(d[1]) - 0.59)
        worst = min(worst, out)
    return worst


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--gap', type=float)
    ap.add_argument('--steps', type=int, default=3000)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    print('a bar of 5 misses the free room by at least', round(planar_margin(), 3))
    cases = [(3, [CHOICES], [(0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]),
             (3, [CHOICES, ((0, False), (1, True), (2, False))],
              [(0, 1, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0), (1, 0, 0)])]
    for N, rules, start in cases:
        legal = {x for x in itertools.product((0, 1), repeat=N)
                 if all(any(x[i] == b for i, b in c) for c in rules)}
        D = 8 * len(rules) + 3 * N + 9
        for e in ([a.gap] if a.gap else [1 / (400 * D), 0.005, 0.02, 0.05, 0.1]):
            _, seen, shown = run(N, rules, start, e, a.steps, a.seed)
            print(f'N={N} M={len(rules)} e={e:.6f} poses={seen["poses"]} '
                  f'plate/e={seen["plate"] / e:.2f} tilt/e={seen["tilt"] / e:.2f} '
                  f'roll={seen["roll"]:.1f} shown={len(shown)}/{len(legal)} '
                  f'illegal={len(shown - legal)} unsettled={seen["bad"]}', flush=True)


if __name__ == '__main__':
    main()
