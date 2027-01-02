"""R8 check 2. Facts 1-3 and the lifting lemma, derived from the inequality model with no label assumed.
For every seat label at either end: how many sign patterns are reachable per interval, which seat is reached at the far end,
and where the handle can be stopped. Compared with the strand rules of P*.  Arguments: number of random n=3 designs."""
import sys, random, itertools, time
from fractions import Fraction as F
from B3_r8_core import *
def injections(n):
    for k in range(n + 1):
        for d in itertools.combinations(range(n), k):
            for im in itertools.permutations(range(n), k): yield dict(zip(d, im))
def check(n, r, c, slots, style, slack, rho):
    R = Rung(n, r, c, slots, style, slack, rho); f = c['f']; inv = {v: k for k, v in f.items()}
    for side, g in ((0, f), (1, inv)):
        for q in range(n):
            seen, stops = R.explore(q, side)
            per = {}
            for k, sg in seen: per.setdefault(k, set()).add(sg)
            assert all(len(v) == 1 for v in per.values()), ('two patterns', side, q)
            lab = lambda k: R.label(next(iter(per[k])))
            if q in g:
                assert set(per) == set(range(R.m)) and not stops
                assert lab(0) == (q if side == 0 else g[q]) and lab(R.m - 1) == (g[q] if side == 0 else q)
            else:
                line = R.stop[('l', q)] if side == 0 else R.stop[('r', q)]
                assert stops == {(line, 1 if side == 0 else -1)}, (stops, line)
                assert lab(0 if side == 0 else R.m - 1) == q
                ks = [k for k in range(R.m) if (R.bp[k + 1] <= line if side == 0 else R.bp[k] >= line)]
                assert set(per) == set(ks)
    return R
if __name__ == '__main__':
    t0 = time.time(); N = int(sys.argv[1]) if len(sys.argv) > 1 else 6; rng = random.Random(8); cnt = 0
    D = [F(0), F(1, 2), F(1)]
    for style in (sys.argv[2:] or ('drawn', 'repaired')):
        for slack, rho in ((EPS, 0), (EPS, 2 * EG), (2 * EPS, 2 * EG)):
            if style == 'repaired' and slack != EPS: continue
            for n in (1, 2):
                for f in injections(n):
                    nd = [q for q in range(n) if q not in f]; ni = [q for q in range(n) if q not in f.values()]
                    for tm in itertools.product(D, repeat=len(nd)):
                        for tp in itertools.product(D, repeat=len(ni)):
                            if n == 2 and len(nd) == 2 and rng.random() > .25: continue       # thin the largest family
                            for r in ([0] * n, list(range(n))):
                                check(n, r, dict(f=f, w=F(1), tm=dict(zip(nd, tm)), tp=dict(zip(ni, tp))), 2 * n, style, slack, rho); cnt += 1
            for _ in range(N):
                n = 3; f = rng.choice(list(injections(n))); w = rng.choice([F(1, 2), F(1), F(3, 2)])
                dep = [w * F(j, 4) for j in range(5)]
                c = dict(f=f, w=w, tm={q: rng.choice(dep) for q in range(n) if q not in f}, tp={q: rng.choice(dep) for q in range(n) if q not in f.values()})
                check(n, [rng.randint(0, 1) for _ in range(n)], c, 2 * n, style, slack, rho); cnt += 1
            print(style, 'slack/eps', slack / EPS, 'transverse', rho / EG, 'designs so far', cnt, round(time.time() - t0, 1), 's', flush=True)
    print('all agree with the strand rules of P*')
