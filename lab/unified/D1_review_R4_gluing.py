"""Referee R4. Exact rational checks of the formulas that carry the downward induction in Section 4.
Points of |K| are barycentric vectors. E_sigma is modelled by (s, m, w) with w in Q^(k+1) measured by the sup norm
(so that |w| is rational) and m an inert label: the action must never move m or the direction of w."""
import random
from fractions import Fraction as Q
rng = random.Random(11)
def rq(lo=1, hi=30): return Q(rng.randint(lo, hi), rng.randint(1, 12))
def norm(x): S = sum(x.values()); return {v: a/S for v, a in x.items()}
def act(t, x): return norm({v: t.get(v, 1)*a for v, a in x.items()})          # Lambda on |K|
def coords(x, sig):                                                            # x = (s, r, y) on the open star of sig
    m = sum(x[v] for v in sig); r = 1-m
    return {v: x[v]/m for v in sig}, r, ({v: x[v]/r for v in x if v not in sig} if r else None)
def point(s, r, y): return {**{v: (1-r)*a for v, a in s.items()}, **{v: r*a for v, a in (y or {}).items()}}
def sup(w): return max(map(abs, w))
def ext(t, sig, p):                                                            # the extended action of the note
    s, m, w = p; ts = {v: t.get(v, 1)*a for v, a in s.items()}; T = sum(ts.values()); r = sup(w)
    q = 1/(r+(1-r)*T); return {v: a/T for v, a in ts.items()}, m, tuple(q*c for c in w)
def simply_transitive(w0, w1):                                                 # the unique t with t w0 = w1 on W_sigma
    (s, r), (S, R) = w0, w1; T = r*(1-R)/(R*(1-r)); return {v: S[v]*T/s[v] for v in s}
count = 0
for trial in range(4000):
    nS, nL = rng.randint(1, 5), rng.randint(1, 4); sig = list(range(nS)); lk = list(range(nS, nS+nL))
    s = norm({v: rq() for v in sig}); y = norm({v: rq() for v in lk}); r = Q(rng.randint(1, 40), 41)
    x = point(s, r, y); k = rng.randint(2, 4)
    u = [Q(rng.randint(-9, 9), 9) for _ in range(k+1)]; u[rng.randrange(k+1)] = Q(rng.choice([-1, 1])); w = tuple(r*c for c in u)
    t, t2 = {v: rq() for v in sig}, {v: rq() for v in sig}
    # covering: reading of the moved pose = moved reading, y and the direction w/|w| unchanged
    S, m, W = ext(t, sig, (s, 'm', w)); sx, rx, yx = coords(act(t, x), sig)
    assert (S, sup(W), y) == (sx, rx, yx) and [c/sup(W) for c in W] == list(u) and 0 < sup(W) < 1
    # group law, identity, also on the new points w=0
    for ww in (w, tuple(0*c for c in w)):
        a = ext(t2, sig, ext(t, sig, (s, 'm', ww))); b = ext({v: t[v]*t2[v] for v in sig}, sig, (s, 'm', ww)); assert a == b
        assert ext({}, sig, (s, 'm', ww)) == (s, 'm', ww)
    # on sigma^o the extended action is the action of |K|
    z = act(t, {**s, **{v: Q(0) for v in lk}}); assert all(z[v] == ext(t, sig, (s, 'm', (Q(0),)))[0][v] for v in sig) and all(z[v] == 0 for v in lk)
    # simple transitivity on W_sigma
    s2 = norm({v: rq() for v in sig}); r2 = Q(rng.randint(1, 40), 41); g = simply_transitive((s, r), (s2, r2))
    a = coords(act(g, x), sig); assert (a[0], a[1], a[2]) == (s2, r2, y)
    # continuity at the new points: displacement in w is at most |w|/min(1,T)
    T = sum(t[v]*s[v] for v in sig); assert sup(W) <= r/min(1, T)
    if nS >= 2:
        # nested tau < sigma: the restriction of Lambda_sigma to Lambda_tau covers the action, and slices are as claimed
        tau = sorted(rng.sample(sig, rng.randint(1, nS-1))); lam = [v for v in sig if v not in tau]
        tt = {v: t[v] for v in tau}; A = ext(tt, sig, (s, 'm', w)); B = act(tt, x); cs = coords(B, sig); assert (A[0], sup(A[2])) == cs[:2]
        st, rt, yt = coords(x, tau); cB = coords(B, tau); assert cB[2] == yt          # Lambda_tau fixes the direction in L_tau
        # slice over w_0=(s_0,r_0): {(lambda', w) : |w| < r_0} -> points of sigma^o x E^1; bijective with the stated inverse
        s0, r0 = st, rt; lp = norm({v: rq() for v in lam}); rr = r0*Q(rng.randint(0, 40), 41)
        sp = {**{v: (1-r0)*s0[v]/(1-rr) for v in tau}, **{v: (r0-rr)*lp[v]/(1-rr) for v in lam}}
        assert sum(sp.values()) == 1 and all(a > 0 for a in sp.values())
        X = {**{v: (1-rr)*sp[v] for v in sig}, **{v: rr*a for v, a in y.items()}}; c0 = coords(X, tau); assert c0[:2] == (s0, r0)
        mm = sum(X[v] for v in lam); assert norm({v: X[v] for v in lam}) == lp and mm == r0-rr > 0 and coords(X, sig)[1] == rr
        # moving w_0 by Lambda_tau carries the slice to the slice, lambda' and the direction of w fixed
        D = act(tt, X); cD = coords(D, tau); E = coords(act(tt, x), tau); assert cD[:2] == E[:2]
        assert norm({v: D[v] for v in lam}) == lp and (rr == 0 or coords(D, sig)[2] == y)
    count += 1
print(count, "random configurations: covering, group law, new points, simple transitivity, nesting and slices all exact")
# index arithmetic: for every d, every face dimension and every stage of the induction
n = 0
for d in range(3, 40):
    for i in range(d-3, -1, -1):
        for dt in range(0, i+1):
            l = d-dt-1; assert l >= 2
            if i == d-3: assert i-dt-1 == l-3                              # the start slice uses exactly L^(l-3)
            present = [j for j in range(0, l+1) if dt+j+1 > i]; assert min(present) == i-dt and max(present) == l
            assert all((j > i-dt-1) == (j in present) for j in range(l+1))  # the slice omits exactly L^(i-dim tau-1)
            if dt == i: assert i-dt-1 == -1                                # all of L_sigma present when dim sigma = i
            n += 1
    for c in range(3, d+1):                                                # necessity: sigma*tau has codimension >= 3 iff dim tau <= l-3
        l = c-1
        for j in range(0, l+1): assert ((c-j-1) >= 3) == (j <= l-3)
print(n, "index triples (d, i, dim tau) checked; codimension three in K means exactly dim <= l-3 in the link")
# the start: X = {|v|^2 = b(x)} over a simplex with all ridges free; action v -> v sqrt(b(tx)/b(x)) squares to rationals
for trial in range(2000):
    V = range(rng.randint(2, 6)); free = rng.sample(list(V), rng.randint(1, len(V)))      # B = ridges opposite to `free`
    b = lambda x: min(x[v] for v in free); x = norm({**{v: rq(0, 9) if rng.random() < .3 else rq() for v in V}, rng.choice(list(V)): rq()})
    t, t2 = {v: rq() for v in V}, {v: rq() for v in V}
    if b(x) == 0: assert b(act(t, x)) == 0
    else:
        r1, r2 = b(act(t, x))/b(x), b(act(t2, act(t, x)))/b(act(t, x)); assert r1*r2 == b(act({v: t[v]*t2[v] for v in V}, x))/b(x) and b(act(t, x)) > 0
print("2000 start configurations: zero set of b preserved, multiplier is a cocycle")
