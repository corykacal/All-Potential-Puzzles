"""R8 check 9. Small claims."""
import random, itertools, time
from fractions import Fraction as F
from B3_r8_core import *
from B3_r8_kinematics import injections, check
from B3_r8_contract import author_pstar
t0 = time.time(); rng = random.Random(77)
def rand_puzzle(nmax=5, kmax=3):
    n = rng.randint(2, nmax); cm = []
    for _ in range(rng.randint(1, kmax)):
        k = rng.randint(0, n); f = dict(zip(rng.sample(range(n), k), rng.sample(range(n), k))); w = F(rng.randint(1, 3)); D = [w * F(j, 4) for j in range(5)]
        cm.append(dict(f=f, w=w, tm={q: rng.choice(D) for q in range(n) if q not in f}, tp={q: rng.choice(D) for q in range(n) if q not in f.values()}))
    return n, [rng.randint(0, 1) for _ in range(n)], cm, frozenset(rng.sample(range(n), rng.randint(2, n))), frozenset(rng.sample(range(n), rng.randint(1, n - 1)))
def uniform(n, cm, t): return [dict(f=c['f'], w=c['w'], tm={q: t * c['w'] for q in range(n) if q not in c['f']}, tp={q: t * c['w'] for q in range(n) if q not in c['f'].values()}) for c in cm]
fin = 0
for _ in range(1500):
    n, r, cm, I, G = rand_puzzle(); v = pstar(n, r, cm, I, G); assert v == author_pstar(n, r, cm, I, G); fin += 0 < v < INF
print('two independent P* solvers agree on 1500 random puzzles with mixed stop depths,', fin, 'finite and positive')
fa = fb = 0
for _ in range(1500):
    n, r, cm, I, G = rand_puzzle(); a = pstar(n, r, uniform(n, cm, 0), I, G); assert a == menu_value(n, r, cm, I, G); fa += 0 < a < INF
    b = pstar(n, r, uniform(n, cm, 1), I, G); assert b == bounce(n, r, cm, I, G, {(i, s): 2 * c['w'] for i, c in enumerate(cm) for s in (1, -1)}); fb += 0 < b < INF
print('Corollary 2(a),(b) on 1500 random puzzles each,', fa, fb, 'finite and positive')
ex = [dict(f={0: 2}, w=F(1)), dict(f={0: 3}, w=F(3)), dict(f={1: 4}, w=F(3))]; I, G = frozenset({0, 1}), frozenset({3, 4})
print('uniform t=w/2, prices 1,3,3: P*', pstar(5, [0] * 5, uniform(5, ex, F(1, 2)), I, G), 'contract with beta=w', bounce(5, [0] * 5, ex, I, G, {(i, s): c['w'] for i, c in enumerate(ex) for s in (1, -1)}))
c = 0
for style in ('drawn', 'repaired'):
    for n in (1, 2):
        for f in injections(n):
            check(n, list(range(n)), dict(f=f, w=F(0), tm={q: F(0) for q in range(n) if q not in f}, tp={q: F(0) for q in range(n) if q not in f.values()}), 2 * n, style, EPS, 2 * EG); c += 1
print('rungs with no metered corridor (price 0) obey the strand rules:', c, 'designs')
# Theorem 3(1): number of labels that pass +a equals the number that pass -a, whatever the depths
assert all(len(f) == len(set(f.values())) for n in (1, 2, 3, 4) for f in injections(n))
# Theorem 4: follower confined to the guide [-1,4n+1] and within 2*delta of its strand profile on the first ramp
d = F(1, 8)
for n in range(2, 13):
    for m in range(1, n):
        u = 4 * (n - m) - 1
        for i in range(1, n + 1):
            prof = [u + F(4 * i * (x - 2), 4 * n) for x in range(2, 4 * n + 3)]
            exact = all(-1 <= p <= 4 * n + 1 for p in prof); loose = all(p - 2 * d <= 4 * n + 1 and p + 2 * d >= -1 for p in prof)
            assert exact == loose == (i <= m)
print('Theorem 4(2) thresholds exact for n<=12: the push survives the first ramp iff i<=m')
# Theorem 4(1) at the seat lane a=0: relative second coordinate y-p must lie within delta of [0,(2k-1)S]
for k in (1, 2):
    for n in (2, 3):
        S = 12 * (n + 1); span = (-d, (2 * k - 1) * S + d); ok = lambda y, p: span[0] <= y - p <= span[1]
        print(f'k={k} n={n}: plate at (0,2aS), follower p=2 legal on the spine for a =', [a for a in range(k) if ok(2 * a * S, 2)], '; plate at (0,2aS+2), p=0 legal for a =', [a for a in range(k) if ok(2 * a * S + 2, 0)])
print(round(time.time() - t0, 1), 's')
