"""Check the two-body device of research/universal/ball_cage.md (numpy).

The memory block is rebuilt as a union of boxes. A ball head is legal when its
center is at least one radius away from every box. Nothing below uses the
section formulas of the note except where it compares them with the boxes.
"""
import heapq
import itertools
import math

import numpy as np

EPS = 0.05          # corridor and tray slack
L = 12.0            # depth of the lanes
W = 0.6             # half width of a slit
TOL = 1e-9


class Block:
    """edges = ((i, j), ...) with different states 1..n. Lane e lies at y = 4e."""

    def __init__(self, n, edges, ball=1.0, tray=EPS):
        assert all(i != j and 1 <= i <= n and 1 <= j <= n for i, j in edges)
        self.n, self.edges, self.ball, self.tray = n, edges, ball, tray
        m = len(edges)
        self.top = 4 * m + 4
        h = 1 + EPS
        holes = [((-2, h), (-h, self.top + h), (4*s - h, 4*s + h)) for s in range(1, n + 1)]
        for e, ends in enumerate(edges, 1):
            i, j = sorted(ends)
            y = 4 * e
            for s in (i, j):
                holes.append(((0, L), (y - h, y + h), (4*s - h, 4*s + h)))
            holes.append(((L - 1, L + 3), (y - h, y + h), (4*i - h, 4*j + h)))
            holes.append(((-2, L), (y - W, y + W), (4*i, 4*j)))
        self.holes = np.array(holes, float)
        outer = ((-2, L + 7), (-7, self.top + 7), (-3, 4*n + 7))
        cuts = [sorted({*outer[a], *self.holes[:, a].ravel()}) for a in range(3)]
        mid = [np.array([(p + q) / 2 for p, q in zip(c, c[1:])]) for c in cuts]
        g = np.stack(np.meshgrid(*mid, indexing="ij"), -1)
        free = np.zeros(g.shape[:3], bool)
        for hole in self.holes:
            free |= np.all((hole[:, 0] < g) & (g < hole[:, 1]), -1)
        self.solid = ~free
        idx = np.argwhere(self.solid)
        self.lo = np.array([[cuts[a][i[a]] for a in range(3)] for i in idx])
        self.hi = np.array([[cuts[a][i[a] + 1] for a in range(3)] for i in idx])

    def gap(self, q):
        """Distance from each center to the material minus the radius."""
        q = np.asarray(q, float).reshape(-1, 3)
        out = np.full(len(q), np.inf)
        for lo, hi in zip(self.lo, self.hi):
            d = np.maximum(0, np.maximum(lo - q, q - hi))
            out = np.minimum(out, np.sqrt((d * d).sum(1)))
        return out - self.ball

    def legal(self, q):
        return self.gap(q) >= -TOL

    def clearance_in_holes(self, p):
        """Sup distance from points to the complement of one hole containing them."""
        p = np.asarray(p, float).reshape(-1, 3)
        best = np.full(len(p), -np.inf)
        for hole in self.holes:
            best = np.maximum(best, np.minimum(p - hole[:, 0], hole[:, 1] - p).min(1))
        return best

    def connected(self):
        cells = set(map(tuple, np.argwhere(self.solid)))
        todo = [cells.pop()]
        while todo:
            c = todo.pop()
            for a, s in itertools.product(range(3), (-1, 1)):
                d = tuple(c[b] + s * (a == b) for b in range(3))
                if d in cells:
                    cells.remove(d)
                    todo.append(d)
        return not cells

    # constants of the note
    @property
    def rho(self):
        return math.sqrt(self.ball**2 - W * W)

    @property
    def a(self):
        return 1 + EPS - self.ball

    @property
    def kappa(self):
        return 1 + EPS - self.rho

    def levels(self):
        return self.a + self.tray, L - 1 + self.rho - self.tray

    def price(self, d):
        lo, hi = self.levels()
        return 0 if d == 0 else 2 * d * (hi - lo) + 2 * lo


def rotation(w):
    """exp of each rotation vector."""
    w = np.asarray(w, float).reshape(-1, 3)
    t = np.linalg.norm(w, axis=1)
    n = w / np.maximum(t, 1e-300)[:, None]
    k = np.zeros((len(w), 3, 3))
    k[:, 0, 1], k[:, 0, 2], k[:, 1, 2] = -n[:, 2], n[:, 1], -n[:, 0]
    k -= np.transpose(k, (0, 2, 1))
    return np.eye(3) + np.sin(t)[:, None, None] * k + (1 - np.cos(t))[:, None, None] * (k @ k)


def cheapest(block, start, goal, turns, bound):
    """Least raw x travel on a grid of pitch EPS in (q, play of the block along x).

    The two-lane graph with states 1 and 2 has one loop. `turns` is the net number
    of times lane 2 is used from state 2 to state 1.
    """
    u = EPS
    near = lambda c, r: [round(c / u) + i for i in range(-r, r + 1)]
    gx = sorted({*range(-2, 24), *range(24, 210, 6), *range(210, 243)})
    gy = sorted({*near(4, 21), *near(8, 21), *range(60, 181, 5)})
    gz = sorted({*near(4, 6), *near(8, 6), *range(80, 161, 4)})
    pts = np.array(list(itertools.product(gx, gy, gz)), float) * u
    ok = block.legal(pts).reshape(len(gx), len(gy), len(gz))
    ix, iy, iz = (({v: i for i, v in enumerate(g)}) for g in (gx, gy, gz))
    cut = len(gx) // 2
    s = (ix[start[0]], iy[start[1]], iz[start[2]], 0, 0)
    g = (ix[goal[0]], iy[goal[1]], iz[goal[2]], 0, turns)
    dist, heap = {s: 0}, [(0, s)]
    while heap:
        c, v = heapq.heappop(heap)
        if c > dist[v]:
            continue
        if v == g:
            return c * u
        i, j, k, p, t = v
        for di, dj, dk, dp in ((1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),(0,0,1,0),(0,0,-1,0),
                               (0,0,0,1),(0,0,0,-1),(1,0,0,-1),(-1,0,0,1)):
            a, b, e, f = i + di, j + dj, k + dk, p + dp
            if not (0 <= a < len(gx) and 0 <= b < len(gy) and 0 <= e < len(gz) and abs(f) <= 1):
                continue
            if not ok[a, b, e]:
                continue
            step = abs(gx[a] + f - gx[i] - p)
            if not -1 <= gx[a] + f <= 241:
                continue
            w = t
            if {i, a} == {cut, cut + 1} and gy[j] > 120:
                up = a > i
                w += (1 if up else -1) * (1 if gz[k] > 120 else 0)
            if abs(w) > abs(turns) + 1:
                continue
            n = (a, b, e, f, w)
            if c + step < dist.get(n, math.inf) and (c + step) * u <= bound:
                dist[n] = c + step
                heapq.heappush(heap, (c + step, n))
    return math.inf
