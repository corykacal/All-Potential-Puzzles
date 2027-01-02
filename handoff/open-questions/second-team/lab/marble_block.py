#!/usr/bin/env python3
"""Turn a marble machine into a solid block with identical balls in tunnels.

A marble machine has balls. Each ball has a private track with stations. The track is a
line of two or more stations, or a ring of four stations. A list of clashes names pairs of
stations of different balls that may not be taken at the same time.

All lengths are whole numbers. The ball radius is 14, so two balls are apart when their
centres are at least 28 apart. Contact points on a track are 30 apart.

  python3 marble_block.py demo            build small machines, check them, print sizes
  python3 marble_block.py stl OUT.stl     write a mesh of the block for one small machine
  python3 marble_block.py json IN OUT     read a machine, write the list of tunnels

Input form: {"balls": [2, 3, "ring"], "clashes": [[0, 1, 1, 0], ...]}. A number is the
number of stations of a line. A clash [i, a, j, b] says: not ball i at a and ball j at b.
"""
import itertools, json, sys
from collections import deque

R, STEP, SHIFT, PULL = 14, 30, 15, 6      # ball radius, spacing, sideways shift, pull back
RING = 16                                  # half side of a ring track
RING_LEN = 29                              # contact point to contact point for a relay at a ring
U = 15                                     # the lattice of contact points
CLEAR = 0.4                                # largest clearance covered by the Lean proof

def add(p, q, s=1): return tuple(a + s * b for a, b in zip(p, q))
def mul(s, p): return tuple(s * a for a in p)
def dot(p, q): return sum(a * b for a, b in zip(p, q))
def neg(p): return mul(-1, p)
X, Y, Z = (1, 0, 0), (0, 1, 0), (0, 0, 1)

class Ball:
    """A track. Straight: contact points org + 30 k dir, k = 0..m, ends pulled back by 6 where asked."""
    def __init__(s, org, dir, m=1, lo=False, hi=False, kind="relay", length=None):
        s.org, s.dir, s.m, s.lo, s.hi, s.kind = org, dir, m, lo, hi, kind
        s.length = length or STEP * m
    def contact(s, k): return add(s.org, mul(STEP * k if k < s.m else s.length, s.dir))
    def place(s, k):
        t = (PULL if s.lo else 0) if k == 0 else (s.length - (PULL if s.hi else 0)) if k == s.m else STEP * k
        return add(s.org, mul(t, s.dir))
    def segments(s): return [(s.place(0), s.place(s.m))]
    def stations(s): return s.m + 1
    def axis(s, k): return s.dir
    def neighbours(s, k): return [j for j in (k - 1, k + 1) if 0 <= j <= s.m]
    def leg(s, a, b): return [s.place(a), s.place(b)]

class Ring:
    """A square track of half side 16 in a level plane. Stations 0..3 sit mid-side: +x, +y, -x, -y."""
    kind = "ring"
    def __init__(s, centre): s.centre = centre
    out = (X, Y, neg(X), neg(Y))
    def contact(s, k): return add(s.centre, mul(RING, s.out[k]))
    place = contact
    def corner(s, k): return add(s.contact(k), mul(RING, s.out[(k + 1) % 4]))
    def segments(s): return [(s.corner(k - 1), s.corner(k)) for k in range(4)]
    def stations(s): return 4
    def axis(s, k): return s.out[(k + 1) % 4]
    def neighbours(s, k): return [(k + 1) % 4, (k + 3) % 4]
    def leg(s, a, b): return [s.place(a), s.corner(a if (a + 1) % 4 == b else b), s.place(b)]

class Block:
    def __init__(s): s.balls, s.contacts, s.shown = [], [], []
    def add(s, b): s.balls.append(b); return len(s.balls) - 1
    def grow(s, host, k, g, n, pulled_end=None, kind="relay"):
        """Put a relay next to station k of the host. It leaves along g, shifted by 15 n.
        pulled_end = (ball, station) makes the far end a guest of that station too."""
        O = s.balls[host].contact(k)
        L = RING_LEN if s.balls[host].kind == "ring" else STEP
        b = Ball(add(O, mul(SHIFT, n)), g, 1, True, pulled_end is not None, kind, L)
        j = s.add(b); s.contacts.append((host, k, j, 0))
        if pulled_end: s.contacts.append((pulled_end[0], pulled_end[1], j, 1))
        return j
    def path(s, host, k, steps):
        for g, n in steps: host, k = s.grow(host, k, g, n), 1
        return host, k

def compile_machine(machine):
    """Returns the block. The first balls of the block are the balls of the machine, in order."""
    B = Block(); kinds = machine["balls"]; clashes = [tuple(c) for c in machine["clashes"]]
    for i, a, j, b in clashes: assert i != j
    use = {}
    for e, (i, a, j, b) in enumerate(clashes):
        use.setdefault((i, a), []).append(e); use.setdefault((j, b), []).append(e)
    # widths of the columns next to each ball
    x = 0; top = 0; plan = []
    for i, kd in enumerate(kinds):
        if kd == "ring": left, right = 52, 52
        else:
            left = 24 * (kd // 2) + 9 if kd > 1 else 9
            right = 24 * ((kd + 1) // 2) + 9
        x0 = x + 12 * -(-(left + 6) // 12); x = x0 + right + 6; plan.append(x0)
        b = Ring((x0 * 5, 0, 0)) if kd == "ring" else Ball((x0 * 5, 0, 0), Z, kd - 1, kind="line")
        B.add(b); B.shown.append(i); top = max(top, 12 if kd == "ring" else 6 * kd + 6)
    base = 12 * -(-(top + 12) // 12)
    level = lambda e: base + 24 * e
    ends = {}
    for i, kd in enumerate(kinds):
        for a in range(B.balls[i].stations()):
            if (i, a) not in use: continue
            if kd == "ring": foot, sx = ring_lead(B, i, a)
            else:
                sx = 1 if a % 2 == 0 else -1
                rank = len([c for c in range(a, kd) if c % 2 == a % 2])
                N = 4 * rank if sx > 0 else 4 * rank - 1
                foot = wire(B, i, a, mul(sx, X), N)
            es = sorted(use[(i, a)]); z = B.balls[foot[0]].contact(1)[2] // 5; assert z % 12 == 6, z
            foot = B.grow(*foot, Z, neg(Y)), 1; z += 6; e_i = 0; side = 1
            while True:
                if z % 12 == 0 and side == 1 and es[e_i] * 24 + base == z:
                    sxv = mul(sx, X)
                    ends[(i, a, es[e_i])] = B.path(*foot, [(neg(sxv), neg(Y)), (Y, neg(Z)), (Z, neg(sxv)), (Y, sxv)])
                    e_i += 1
                    if e_i == len(es): break
                foot = B.path(*foot, [(mul(sx * side, X), Y), (Z, neg(Y))]); z += 6; side = -side
    for e, (i, a, j, b) in enumerate(clashes):
        p, q = ends[(i, a, e)], ends[(j, b, e)]
        cp, cq = B.balls[p[0]].contact(1), B.balls[q[0]].contact(1)
        if cp[0] > cq[0]: p, q, cp, cq = q, p, cq, cp
        N = (cq[0] - cp[0]) // STEP; assert cp[1:] == cq[1:] and (cq[0] - cp[0]) % STEP == 0 and N >= 1
        f = p; up = True
        for t in range(N):
            n = neg(Z) if t == 0 else neg(Y)
            j = B.grow(*f, X, n, q if t == N - 1 else None)
            if t < N - 1: f = (B.grow(j, 1, Z if up else neg(Z), Y), 1); up = not up
    return B

def wire(B, i, a, d, N):
    f = (B.grow(i, a, d, Y), 1); up = True
    for t in range(N - 1):
        f = B.path(*f, [(Z if up else neg(Z), neg(Y)), (d, Y)]); up = not up
    return f

def ring_lead(B, i, a):
    """Lead a ring station to its own column. The last relay runs along x at y = 15, z = 30."""
    nx, ny, nz = neg(X), neg(Y), neg(Z)
    d = B.balls[i].out[a]; f = (B.grow(i, a, d, Z), 1)
    if a in (0, 2):
        return B.path(*f, [(Z, ny), (Y, d), (d, nz)]), (1 if a == 0 else -1)
    if a == 1:                                   # runs to the right at y = 45
        f = B.path(*f, [(X, nz)]); up = True
        for t in range(5): f = B.path(*f, [(Z if up else nz, Y), (X, ny)]); up = not up
        return B.path(*f, [(ny, Z), (X, nz)]), 1
    f = B.path(*f, [(nx, nz)]); up = True        # runs to the left at y = -45
    for t in range(4): f = B.path(*f, [(Z if up else nz, ny), (nx, Y)]); up = not up
    return B.path(*f, [(Y, Z), (nx, Z), (Y, nz), (nx, Z)]), -1

# ---------------------------------------------------------------- exact checks
def box(seg): return [(min(a, b), max(a, b)) for a, b in zip(*seg)]
def gap(s, t):
    """Largest distance of two boxes along one axis."""
    return max(max(a0 - b1, b0 - a1) for (a0, a1), (b0, b1) in zip(box(s), box(t)))
def dist2(s, t):
    return sum(max(0, a0 - b1, b0 - a1) ** 2 for (a0, a1), (b0, b1) in zip(box(s), box(t)))

def validate(B):
    """The conditions of the theorem: every pair is a contact, a pair of twins, or 30 apart along an axis."""
    host = {}; guests = {}
    for (i, k, j, e) in B.contacts:
        bi, bj = B.balls[i], B.balls[j]; O = bi.contact(k); f = bi.axis(k)
        assert (bj.lo if e == 0 else bj.hi) and (j, e) not in host
        g = bj.dir if e == 0 else neg(bj.dir); n = add(bj.contact(0 if e == 0 else 1), O, -1)
        assert dot(f, g) == 0 and dot(n, f) == 0 and dot(n, g) == 0 and dot(n, n) == SHIFT ** 2, (i, k, j, e, n)
        assert add(bj.place(0 if e == 0 else bj.m), O, -1) == add(mul(PULL, g), n)
        if bi.kind != "ring": assert not (k == 0 and bi.lo) and not (k == bi.m and bi.hi)
        host[(j, e)] = (i, k); guests.setdefault((i, k), []).append((j, g, n))
    near = {frozenset((i, j)) for i, k, j, e in B.contacts}; assert len(near) == len(B.contacts)
    for (i, k), L in guests.items():
        assert len(L) <= 2
        if B.balls[i].kind == "ring": assert len(L) == 1
        if len(L) == 2:
            assert L[0][1] == neg(L[1][1]) and L[0][2] == neg(L[1][2]); near.add(frozenset((L[0][0], L[1][0])))
    for j, b in enumerate(B.balls):
        if b.kind != "ring": assert b.lo == ((j, 0) in host) and b.hi == ((j, 1) in host)
    segs = [(i, s) for i, b in enumerate(B.balls) for s in b.segments()]
    cell = {}                                    # coarse hashing, so that large blocks stay quick
    size = 60
    for idx, (i, s) in enumerate(segs):
        for c in itertools.product(*[range((lo - 31) // size, (hi + 31) // size + 1) for lo, hi in box(s)]):
            cell.setdefault(c, []).append(idx)
    worst = 10 ** 9; seen = set()
    for L in cell.values():
        for p, q in itertools.combinations(L, 2):
            i, j = segs[p][0], segs[q][0]
            if i == j or (p, q) in seen or frozenset((i, j)) in near: continue
            seen.add((p, q)); g = gap(segs[p][1], segs[q][1]); worst = min(worst, g)
            assert g >= STEP, ("too close", i, j, segs[p][1], segs[q][1], g)
    return worst

def clash_table(B):
    T = {}
    for i, k, j, e in B.contacts:
        T.setdefault((i, k), []).append((j, e)); T.setdefault((j, e), []).append((i, k))
    return T

def check_moves(B):
    """Every step of a ball between neighbouring stations, against every allowed place of its
    contact partners and twins, keeps the centres at least 28 apart on the exact tracks."""
    T = clash_table(B); pairs = set()
    for i, k, j, e in B.contacts: pairs |= {(i, j), (j, i)}
    G = {}
    for i, k, j, e in B.contacts: G.setdefault((i, k), []).append(j)
    for L in G.values():
        if len(L) == 2: pairs |= {(L[0], L[1]), (L[1], L[0])}
    least = 10 ** 9
    for i, j in pairs:
        for a in range(B.balls[i].stations()):
            for a2 in B.balls[i].neighbours(a):
                leg = B.balls[i].leg(a, a2)
                for b in range(B.balls[j].stations()):
                    if (j, b) in T.get((i, a), []) or (j, b) in T.get((i, a2), []): continue
                    q = B.balls[j].place(b)
                    for s in zip(leg, leg[1:]): least = min(least, dist2(s, (q, q)))
    assert least >= (2 * R) ** 2; return least

def play_graph(n_st, nbr, table, start, limit=2000000):
    """All arrangements reachable by single moves. Returns the set of arrangements and the moves."""
    seen = {start}; Q = deque([start]); moves = []
    while Q:
        s = Q.popleft()
        for i in range(len(s)):
            for k in nbr(i, s[i]):
                if any(s[j] == b for j, b in table.get((i, k), ())): continue
                t = s[:i] + (k,) + s[i + 1:]; moves.append((s, t, i))
                if t not in seen: seen.add(t); Q.append(t); assert len(seen) < limit, "too many"
    return seen, moves

def compare(machine):
    """Plays of the block, seen on the shown balls only, against plays of the machine."""
    B = compile_machine(machine); worst = validate(B); least = check_moves(B)
    m = len(machine["balls"]); T = {}
    for i, a, j, b in machine["clashes"]:
        T.setdefault((i, a), []).append((j, b)); T.setdefault((j, b), []).append((i, a))
    nb = lambda i, k: B.balls[i].neighbours(k)
    st = [B.balls[i].stations() for i in range(m)]
    legal = [s for s in itertools.product(*map(range, st))
             if not any(s[i] == a and s[j] == b for i, a, j, b in machine["clashes"])]
    CT = clash_table(B); todo = set(legal); groups = 0; states = 0
    out = {}
    for i, k, j, e in B.contacts: out.setdefault((i, k), []).append(j)
    def settle(s):                      # relays: forward only where forced
        full = list(s) + [None] * (len(B.balls) - m)
        stack = [(i, s[i]) for i in range(m)]
        for j in range(m, len(B.balls)): full[j] = 0
        # a relay must leave end e when its host stands at that contact
        ch = True
        while ch:
            ch = False
            for i, k, j, e in B.contacts:
                if full[i] == k and full[j] == e: full[j] = 1 - e; ch = True
        return tuple(full)
    while todo:
        s = next(iter(todo)); A, mA = play_graph(st, nb, T, s); groups += 1; todo -= A
        full = settle(s)
        C, mC = play_graph(None, nb, CT, full); states += len(C)
        shown = {c[:m] for c in C}; assert shown == A, ("different positions", s)
        sa = {(u, v) for u, v, i in mA}; sc = {(u[:m], v[:m]) for u, v, i in mC if i < m}
        assert sa == sc, "different moves"
        # from EVERY arrangement of the relays every move of the machine can still be made:
        fib = {}
        for c in C: fib.setdefault(c[:m], set()).add(c)
        for c0, F in fib.items():       # fibres are connected by relay moves alone
            r0 = next(iter(F)); seen = {r0}; Q = [r0]
            while Q:
                c = Q.pop()
                for i in range(m, len(c)):
                    if any(c[j] == b for j, b in CT.get((i, 1 - c[i]), ())): continue
                    t = c[:i] + (1 - c[i],) + c[i + 1:]
                    if t not in seen: seen.add(t); Q.append(t)
            assert seen == F
        # the number of relay arrangements reached is the number of legal ones
    lo = [min(min(p[a], q[a]) for b in B.balls for p, q in b.segments()) for a in range(3)]
    hi = [max(max(p[a], q[a]) for b in B.balls for p, q in b.segments()) for a in range(3)]
    return dict(balls=len(B.balls), contacts=len(B.contacts), legal=len(legal), groups=groups, states=states,
                gap=worst, closest=round(least ** .5, 3), size=[h - l + 2 * R + 12 for l, h in zip(lo, hi)]), B

MACHINES = {
    "one clash": {"balls": [2, 2], "clashes": [[0, 1, 1, 1]]},
    "middle station": {"balls": [3, 2], "clashes": [[0, 1, 1, 0]]},
    "two clashes at one station": {"balls": [2, 2, 2], "clashes": [[0, 0, 1, 0], [0, 0, 2, 1]]},
    "ring": {"balls": ["ring", 2], "clashes": [[0, 0, 1, 0]]},
    "ring, north": {"balls": ["ring", 2], "clashes": [[0, 1, 1, 0]]},
    "ring, west": {"balls": ["ring", 2], "clashes": [[0, 2, 1, 1]]},
    "ring, south": {"balls": [2, "ring"], "clashes": [[1, 3, 0, 0]]},
}

if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "demo"
    if what == "demo":
        for name, M in MACHINES.items(): print(name, compare(M)[0], flush=True)
