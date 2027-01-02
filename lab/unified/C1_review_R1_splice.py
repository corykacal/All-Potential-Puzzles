"""Referee R1. Numerical test of Steps 1-2 of NOTE.md (splice formulas, Lemma 1, closeness list).

Setting: Q = [-3,3]^3 (convex, so c(p,q,s) = (1-s)p + s q), meters phi_1 = x, phi_2 = y.
Family: y = (A,B) in a square, gamma_y(t) = base path + bumps + a SMALL FAST WIGGLE whose variation
does not tend to zero with its amplitude.  So V_j(gamma_y|[0,t]) is discontinuous in y (only lsc).

Checks
 1. exact splices built from M' points with equal h^i cost at most b (the algebra inside Lemma 1);
 2. G_i, J_i are continuous, start at a, end at e, for all i including i=0, r-1, r;
 3. the four pairs of the closeness list are uniformly close, with the explicit bound
      eta = 2*chi(eps+osc(1/r))     (chi(d)=d here, since c is linear);
    and eta -> 0 as r grows with eps = 1/r;
 4. an approximate splice can exceed the cap by a fixed amount while being uniformly near an exact legal one
    (so "near P_b in the uniform metric" is really needed, legality of G_i is false in general).
Run: python3 -I C1_review_R1_splice.py
"""
import math, random

random.seed(1)
GRID = 4000
TS = [k / GRID for k in range(GRID + 1)]


def path(A, B):
    """a = (0,0,0), e = (1,0,0).  The wiggle has amplitude |A| and period 2|A|: it tends to 0 uniformly,
    but its variation does not.  The path depends continuously on (A,B) in the uniform metric."""
    amp = abs(A)

    def g(t):
        s = math.sin(math.pi * t)
        wig = amp * 4 * t * (1 - t) * math.sin(math.pi * t / amp) if amp else 0.0
        return (t + wig, B * s, A * s)
    return g


def sample(g):
    return [g(t) for t in TS]


def var(vals, j, lo, hi):
    """variation of coordinate j on [lo,hi], lo,hi multiples of 1/GRID"""
    i0, i1 = round(lo * GRID), round(hi * GRID)
    return sum(abs(vals[k + 1][j] - vals[k][j]) for k in range(i0, i1))


def dist(p, q):
    return max(abs(x - y) for x, y in zip(p, q))


def lerp(p, q, s):
    return tuple((1 - s) * x + s * y for x, y in zip(p, q))


def G(i, r, u, w):
    if i == 0:
        return list(w)
    if i == r:
        return list(u)
    a, b = i * GRID // r, (i + 1) * GRID // r
    out = list(u[:a + 1])
    for k in range(a + 1, b + 1):
        out.append(lerp(u[a], w[k], (k - a) / (b - a)))
    return out + list(w[b + 1:])


def J(i, r, u, v, w):
    """join u to v after t_i, then v to w after t_{i+1}; omit the first join if i=0, the second if i+1=r"""
    first = list(v) if i == 0 else G(i, r, u, v)
    if i + 1 == r:
        return first
    a, b = (i + 1) * GRID // r, (i + 2) * GRID // r
    out = first[:a + 1]
    assert dist(out[a], v[a]) < 1e-12
    for k in range(a + 1, b + 1):
        out.append(lerp(v[a], w[k], (k - a) / (b - a)))
    return out + list(w[b + 1:])


def sup(p, q):
    return max(dist(x, y) for x, y in zip(p, q))


def jump(p):
    return max(dist(p[k], p[k + 1]) for k in range(GRID))


def osc(paths, width):
    m = round(width * GRID)
    worst = 0
    for p in paths:
        for k in range(0, GRID - m + 1, max(1, m // 5)):
            seg = p[k:k + m + 1:max(1, m // 20)]
            for j in range(3):
                c = [x[j] for x in seg]
                worst = max(worst, max(c) - min(c))
    return worst


b = (3.0, 3.0)
fam = [(0.0, 0.0)]
for _ in range(12):                       # clusters: a base parameter and nearby parameters
    B0 = random.uniform(-1, 1)
    for A0 in (random.uniform(0.2, 0.9), 0.02, 0.01, 0.005):
        fam.append((A0, B0))
        for _ in range(3):
            fam.append((A0 + random.uniform(-1, 1) * 0.02 * A0 * A0, B0 + random.uniform(-0.01, 0.01)))
    fam.append((0.0, B0))
paths = [sample(path(*y)) for y in fam]
for p in paths:
    assert dist(p[0], (0, 0, 0)) < 1e-9 and dist(p[-1], (1, 0, 0)) < 1e-9
    assert all(var(p, j, 0, 1) <= b[j] for j in (0, 1))
print("family inside the caps; V_x of the limit path A=0:", round(var(paths[0], 0, 0, 1), 4),
      " V_x for A=0.02, 0.01, 0.005:", [round(var(sample(path(A, 0)), 0, 0, 1), 4) for A in (0.02, 0.01, 0.005)])

# 1. algebra of Lemma 1 on exact data: choose h^i legal for each path, equal at i and i+1
r = 20
bad = 0
for _ in range(400):
    i = random.randrange(1, r - 1)
    trip = [random.choice(paths) for _ in range(3)]
    for j in (0, 1):
        pre = [var(p, j, 0, i / r) for p in trip]
        mid = [var(p, j, i / r, (i + 1) / r) for p in trip]
        suf = [var(p, j, (i + 1) / r, 1) for p in trip]
        # a common (h^i, h^{i+1}) exists iff max pre <= h, h + max mid <= h', h' + max suf <= b
        if max(pre) + max(mid) + max(suf) <= b[j]:
            h = max(pre)
            h2 = b[j] - max(suf)
            assert pre[0] <= h and mid[1] <= h2 - h + 1e-12 and suf[2] <= b[j] - h2 + 1e-12
            bad += pre[0] + mid[1] + suf[2] > b[j] + 1e-12
print("1. exact splices over the cap:", bad)

# 2, 3. continuity, endpoints and the closeness list, with eps = 1/r
for r in (10, 20, 40, 80):
    eps = 1 / r
    o1 = osc(paths, 1 / r)
    worst = [0, 0, 0, 0]
    wj = 0
    cnt = 0
    for i in range(0, r):
        for _ in range(60):
            base = random.randrange(len(fam))
            near = [p for p, y in zip(paths, fam) if abs(y[1] - fam[base][1]) < 0.02]
            u, v, w, v2 = (random.choice(near) for _ in range(4))
            a, c = i * GRID // r, (i + 1) * GRID // r
            quad = (u, v, w, v2)
            if max(dist(p[a], q[a]) for p in quad for q in quad) >= eps:
                continue
            if max(dist(p[c], q[c]) for p in quad for q in quad) >= eps:
                continue
            cnt += 1
            g, k = G(i, r, u, w), J(i, r, u, v, w)
            for p in (g, k):
                assert len(p) == GRID + 1 and dist(p[0], (0, 0, 0)) < 1e-9 and dist(p[-1], (1, 0, 0)) < 1e-9
                wj = max(wj, jump(p))
            worst[0] = max(worst[0], sup(g, J(i, r, u, w, w)))
            worst[1] = max(worst[1], sup(G(i + 1, r, u, w), J(i, r, u, u, w)))
            worst[2] = max(worst[2], sup(G(i, r, u, u), u), sup(J(i, r, u, u, u), u))
            worst[3] = max(worst[3], sup(k, J(i, r, u, v2, w)))
    eta = 2 * (eps + o1)
    assert max(worst) <= eta
    print(f"2/3. r={r:3d} triples={cnt:5d} max grid jump={wj:.4f}  pair distances="
          + " ".join(f"{x:.3f}" for x in worst) + f"  bound eta={eta:.3f}")

# 4. cap violation of an approximate splice that is uniformly close to an exact legal one
A = 0.005
p = sample(path(A, 0))
q = paths[0]
bb = var(q, 0, 0, 1)                      # cap tight for the limit path (=1)
g = G(10, 20, p, q)
print(f"4. cap {bb:.3f}: splice at distance {sup(g, q):.4f} from a legal path has V_x = {var(g, 0, 0, 1):.3f}")
