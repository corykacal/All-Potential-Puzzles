"""About Face, rule level: the board, every legal move found in the real slots, the route, and the push test.

Run: python about_face_rule.py            (two to three minutes)
     BOARD=two_step python about_face_rule.py   (the same test for Two-Step)
The bar is two feet 38 mm apart. Each foot rides the centre line of a slot, with `slack` mm of play per side.
`drive` pushes one point of the bar slowly along its path with dry friction at both feet and reports
whether the move finishes.
"""
import math, os, sys
from collections import deque, defaultdict
import numpy as np

BOARD = os.environ.get('BOARD', 'about_face')
GRID = [(q, r) for q in range(-2, 3) for r in range(-2, 3) if abs(q + r) <= 2]
if BOARD == 'about_face':
    D, NODES = 38.0, GRID
    SLOTS = [tuple(int(v) for v in s.replace('/', '-').split('-')) for s in
             ("0-4/1 0-1/4 1-5/4 2-6/5 3-8/7 4-9/5 4-1/5 5-2/1 7-12/8 7-8/12 7-3/8 8-13/12 10-11/6 10-6/5 "
              "12-16/13 13-9/8 14-18/17 15-11/10 17-18/14 17-14/13 18-15/14").split()]
    OUT, IN = (12, 7), (4, 3)          # (big foot, small foot)
else:                                  # Two-Step: centre, from, to
    D = 28.0
    _g = """-2 0 -1 -1 -1 0;-1 -1 -1 0 -2 0;-1 0 -2 1 -2 0;-1 0 -2 0 -1 -1;-1 1 -2 2 -2 1;-1 1 -2 1 -1 0;-1 2 -2 2 -1 1;0 -2 1 -2 0 -1;
    0 -1 -1 -1 0 -2;0 0 1 0 0 1;0 0 1 -1 1 0;0 1 -1 1 0 0;0 2 -1 2 0 1;1 -1 0 0 0 -1;1 0 2 -1 2 0;1 1 0 2 0 1;1 2 0 2 1 1;2 -3 2 -2 1 -2;
    2 -1 1 0 1 -1;2 1 1 1 2 0;3 -2 2 -1 2 -2"""
    _g = [[int(x) for x in row.split()] for row in _g.split(';')]
    NODES = GRID + sorted({(g[0], g[1]) for g in _g} - set(GRID)); _n = {p: i for i, p in enumerate(NODES)}
    SLOTS = [(_n[g[2], g[3]], _n[g[4], g[5]], _n[g[0], g[1]]) for g in _g]
    OUT, IN = (_n[-1, 1], _n[0, 1]), (_n[1, 0], _n[0, 1])
XY = np.array([(D * (q + r / 2), D * math.sqrt(3) / 2 * r) for q, r in NODES])


def arc(slot, t):
    """Point and unit tangent at fraction t of a slot."""
    a, b, c = slot
    va, vb = XY[a] - XY[c], XY[b] - XY[c]
    a0 = math.atan2(va[1], va[0]); d = (math.atan2(vb[1], vb[0]) - a0 + math.pi) % (2 * math.pi) - math.pi
    th = a0 + np.asarray(t) * d
    s = 1 if d > 0 else -1
    return XY[c] + D * np.stack([np.cos(th), np.sin(th)], -1), s * np.stack([-np.sin(th), np.cos(th)], -1)


def components(slack, n=240):
    """Joined corners of every pair of slots: {(P,Q): {(P2,Q2): (i,j,mask)}}. Both feet may travel at once."""
    from scipy import ndimage
    t = np.linspace(0, 1, n + 1); moves = defaultdict(dict)
    for s in SLOTS:                                        # a slot must really run round its centre
        assert abs(np.linalg.norm(XY[s[0]] - XY[s[2]]) - D) < 1e-6 and abs(np.linalg.norm(XY[s[1]] - XY[s[2]]) - D) < 1e-6
    pts = [arc(s, t)[0] for s in SLOTS]
    for i, a in enumerate(SLOTS):
        for j, b in enumerate(SLOTS):
            gap = np.linalg.norm(pts[i][:, None] - pts[j][None], axis=-1) - D
            free = np.abs(gap) <= 2 * slack
            lab, k = ndimage.label(free, np.ones((3, 3)))
            ends = [(x, y) for x in (0, 1) for y in (0, 1) if lab[x * n, y * n] and abs(gap[x * n, y * n]) < 1e-6]
            for e in ends:
                for f in ends:
                    if e != f and lab[e[0] * n, e[1] * n] == lab[f[0] * n, f[1] * n]:
                        u, v = (a[e[0]], b[e[1]]), (a[f[0]], b[f[1]])
                        if u == v: continue
                        if u[0] != v[0] and u[1] != v[1] and ((a[2] == u[1] and b[2] == v[0]) or (b[2] == u[0] and a[2] == v[1])): continue   # two single swings, not one move
                        old = moves[u].get(v)
                        if old is None: moves[u][v] = (i, j, e, f)
    return moves


def bfs(moves, start):
    dist, prev, q = {start: 0}, {}, deque([start])
    while q:
        u = q.popleft()
        for v in sorted(moves[u]):
            if v not in dist: dist[v] = dist[u] + 1; prev[v] = u; q.append(v)
    return dist, prev


def curve(move, n=60):
    """Exact poses along a move, both feet on their centre lines, bar exactly D long."""
    i, j, e, f = move
    a, b = SLOTS[i], SLOTS[j]
    N = 480; t = np.linspace(0, 1, N + 1)
    gap = np.linalg.norm(arc(a, t)[0][:, None] - arc(b, t)[0][None], axis=-1) - D
    # walk the free band by breadth first search, then pull every cell onto the exact curve
    free = np.abs(gap) <= 0.35
    s, g = (e[0] * N, e[1] * N), (f[0] * N, f[1] * N); prev = {s: None}; q = deque([s])
    while q:
        u = q.popleft()
        if u == g: break
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)):
            v = (u[0] + dx, u[1] + dy)
            if 0 <= v[0] <= N and 0 <= v[1] <= N and free[v] and v not in prev: prev[v] = u; q.append(v)
    path = [g]
    while prev[path[-1]] is not None: path.append(prev[path[-1]])
    path = path[::-1]
    return a, b, [(x / N, y / N) for x, y in path[:: max(1, len(path) // n)]] + [(g[0] / N, g[1] / N)]


def pull(a, b, s, t):
    """Nearest exact pose: a few Newton steps on |PQ| = D."""
    for _ in range(8):
        (P, tP), (Q, tQ) = arc(a, s), arc(b, t)
        e = Q - P; L = np.linalg.norm(e); g = L - D
        la, lb = math.pi * D / 3, math.pi * D / 3
        ds, dt = -np.dot(e, tP) / L * la, np.dot(e, tQ) / L * lb
        q = ds * ds + dt * dt
        if q < 1e-9 or abs(g) < 1e-9: break
        s, t = min(1, max(0, s - g * ds / q)), min(1, max(0, t - g * dt / q))
    return s, t


def near(p):
    """Best slot for a foot centre: distance to its centre line and the outward normal there."""
    best = None
    for k, (a, b, c, u0, du) in enumerate(ARCS):
        w = p - c; th = (math.atan2(w[1], w[0]) - u0 + math.pi) % (2 * math.pi) - math.pi
        f = min(1.0, max(0.0, th / du)); th = u0 + f * du
        q = c + D * np.array([math.cos(th), math.sin(th)]); r = p - q; L = math.hypot(*r)
        if best is None or L < best[0]: best = (L, r / L if L > 1e-12 else np.array([1.0, 0.0]))
    return best


ARCS = []
for _a, _b, _c in SLOTS:
    _u = XY[_a] - XY[_c]; _v = XY[_b] - XY[_c]; _t = math.atan2(_u[1], _u[0])
    ARCS.append((_a, _b, XY[_c], _t, (math.atan2(_v[1], _v[0]) - _t + math.pi) % (2 * math.pi) - math.pi))


def drive(move, weight, mu, slack=0.35, step=0.1, ahead=1.0):
    """Push the bar along its path, slowly, with dry friction at both feet.

    weight 0 = one finger over the big foot, 1 = over the small foot, 'two' = one finger on each end. A finger only
    pulls toward a target `ahead` mm further on. Returns what happened ('done', 'stuck' on the path, or 'astray'
    into another slot) and the largest wall force per unit of finger force met on the way.
    """
    two = weight == 'two'
    if two: weight = 0.5
    a, b, path = curve(move, 240)
    pts = []
    for s, t in path:
        s, t = pull(a, b, s, t); P, Q = arc(a, s)[0], arc(b, t)[0]; pts.append((P, Q))
    F = np.array([P + weight * (Q - P) for P, Q in pts]); n = len(F)
    P, Q = pts[0]; x = (P + Q) / 2; th = math.atan2(*(Q - P)[::-1]); idx = 0; stuck = 0; peak = 0
    gyr = 14.0                                             # mm, turns an angle into a length for the drag of the plate
    lam = np.zeros(4)
    for it in range(6000):
        d = np.array([math.cos(th), math.sin(th)]); P, Q = x - D / 2 * d, x + D / 2 * d; f = P + weight * (Q - P)
        if two:
            while idx < n - 1 and np.linalg.norm(pts[idx][0] - P) + np.linalg.norm(pts[idx][1] - Q) < 2 * ahead: idx += 1
        while not two and idx < n - 1 and np.linalg.norm(F[idx] - f) < ahead: idx += 1
        g = F[idx] - f; L = np.linalg.norm(g)
        if idx == n - 1 and np.linalg.norm(P - pts[-1][0]) < 1.5 and np.linalg.norm(Q - pts[-1][1]) < 1.5: return 'done', peak
        g = g / max(L, 1e-9); perp = np.array([-d[1], d[0]])
        free = np.array([g[0], g[1], (weight - 0.5) * D * np.dot(perp, g) / gyr]) * step
        if two:
            gP, gQ = pts[idx][0] - P, pts[idx][1] - Q; big = max(np.linalg.norm(gP), np.linalg.norm(gQ), 1e-9); gP, gQ = gP / big, gQ / big
            s = gP + gQ; free = np.array([s[0], s[1], D / 2 * np.dot(perp, gQ - gP) / gyr]) * step / 2
        rows = []; gap = []
        for foot, w in ((P, -0.5), (Q, 0.5)):
            L1, nn = near(foot); tt = np.array([-nn[1], nn[0]])
            for v in (-nn, tt): rows.append([v[0], v[1], w * D * np.dot(perp, v) / gyr])
            gap.append(slack - L1)
        J = np.array(rows); W = J @ J.T; u0 = J @ free; lam[:] = 0
        for _ in range(60):
            for k in (0, 2):
                lam[k] = max(0.0, lam[k] - (u0[k] + W[k] @ lam + min(gap[k // 2], 1.0)) / W[k, k])
                lim = mu * lam[k]
                lam[k + 1] = min(lim, max(-lim, lam[k + 1] - (u0[k + 1] + W[k + 1] @ lam) / W[k + 1, k + 1]))
        v = free + J.T @ lam; peak = max(peak, lam[0] / step, lam[2] / step)
        x = x + v[:2]; th += v[2] / gyr
        if np.linalg.norm(v) < 0.01 * step: stuck += 1
        else: stuck = 0
        if stuck > 30: break
    off = min(np.linalg.norm(P - a) + np.linalg.norm(Q - b) for a, b in pts)
    return ('stuck' if off < 2.5 else 'astray'), peak


if __name__ == '__main__':
    WRONG = (OUT[1], OUT[0])
    for slack in (0.05, 0.35, 0.8):
        mv = components(slack)
        d, _ = bfs(mv, IN); d2, _ = bfs(mv, WRONG); dr, _ = bfs(mv, (IN[1], IN[0]))
        print(f"slack {slack}: places {len(set(mv))}, moves {sum(map(len, mv.values()))}, start to goal {d.get(OUT)}, start turned round {dr.get(OUT)}, goal turned round {d2.get(OUT)}, reached {len(d2)}")
    mv = components(0.35); d, prev = bfs(mv, WRONG if BOARD == 'about_face' else IN)
    r = [OUT if BOARD == 'about_face' else min((OUT, WRONG), key=lambda z: d.get(z, 999))]
    while r[-1] in prev: r.append(prev[r[-1]])
    r = r[::-1]; both = sum(a[0] != b[0] and a[1] != b[1] for a, b in zip(r, r[1:]))
    print('route', r, 'length', len(r) - 1, 'moves with both feet', both)
    steps = list(zip(r, r[1:]))
    single = [(u, v) for u, v in steps if u[0] == v[0] or u[1] == v[1]]; double = [x for x in steps if x not in single]
    from collections import Counter
    for mu in (0.0, 0.3, 0.6):
        show = lambda o: dict(Counter(x[0] for x in o)) | {'wall force': round(float(max([x[1] for x in o if x[0] == 'done'], default=0)), 2)}
        print(f"friction {mu}")
        print('   single swings, one finger on the moving foot', show([drive(mv[u][v], 0.0 if u[1] == v[1] else 1.0, mu) for u, v in single]))
        for w, name in ((0.0, 'big end'), (0.5, 'middle'), (1.0, 'small end')): print('   both feet, one finger at the', name, show([drive(mv[u][v], w, mu) for u, v in double]))
        print('   every move, a finger on each end', show([drive(mv[u][v], 'two', mu) for u, v in steps]), flush=True)
