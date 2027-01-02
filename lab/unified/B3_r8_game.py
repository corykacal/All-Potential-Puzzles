"""R8 check 3. The physical game on a fine handle grid against P*.  Hidden states are sign patterns derived from the
inequality model, never the labels of P*.  Arguments: number of random puzzles with n=2,k=2 and with n=3."""
import sys, random, itertools, time
from B3_r8_core import *
from B3_r8_kinematics import injections
def design(rng, n, den=4, ws=(F(1, 2), F(1), F(3, 2), F(2))):
    f = rng.choice(list(injections(n))); w = rng.choice(ws); D = [w * F(j, den) for j in range(den + 1)]
    D = [d for d in D if (4 * d).denominator == 1]
    return dict(f=f, w=w, tm={q: rng.choice(D) for q in range(n) if q not in f}, tp={q: rng.choice(D) for q in range(n) if q not in f.values()})
def build(n, r, cmds, style='drawn'):
    slots = max(len(strands(n, c['f'])) for c in cmds)
    main = [Rung(n, r, c, slots, style, 2 * EPS if style == 'drawn' else EPS, 2 * EG) for c in cmds]
    sharp = [Rung(n, r, c, slots, style, 0, 0) for c in cmds]
    return main, sharp
if __name__ == '__main__':
    t0 = time.time(); rng = random.Random(88); N2, N3 = (int(x) for x in (sys.argv[1:3] + ['30', '10'])[:2]); tot = fin = 0
    def run(n, r, cmds, style, h, IG):
        global tot, fin
        main, sharp = build(n, r, cmds, style)
        for I, G in IG:
            v = pstar(n, r, cmds, I, G)
            a = phys(n, r, main, sharp, I, G, h)      # the player sees displays exactly (canonical nature)
            b = phys(n, r, main, main, I, G, h)       # the player sees only display signs forced over the whole fibre
            assert a == b == v, (n, r, cmds, I, G, style, v, a, b); tot += 1; fin += 0 < v < INF
    def subsets(n): return [frozenset(x) for k in range(1, n + 1) for x in itertools.combinations(range(n), k)]
    IG2 = [(I, G) for I in subsets(2) for G in subsets(2) if len(G) < 2]
    for style in (sys.argv[3:] or ('drawn', 'repaired')):
        for f in injections(2):
            nd = [q for q in range(2) if q not in f]; ni = [q for q in range(2) if q not in f.values()]
            for t in (F(0), F(1, 2), F(1)):
                for u in (F(0), F(1, 2), F(1)):
                    tm = dict(zip(nd, (t, u))); tp = dict(zip(ni, (u, t)))
                    for r in ([0, 0], [0, 1]): run(2, r, [dict(f=f, w=F(1), tm=tm, tp=tp)], style, F(1, 4), IG2)
        print(style, 'n=2 k=1 family done', tot, 'games', fin, 'with finite positive value', round(time.time() - t0, 1), 's', flush=True)
        for _ in range(N2):
            r = [0, 0] if rng.random() < .7 else [0, 1]; cmds = [design(rng, 2), design(rng, 2)]
            run(2, r, cmds, style, F(1, 4), rng.sample(IG2, 4))
        print(style, 'n=2 k=2 random done', tot, fin, round(time.time() - t0, 1), 's', flush=True)
        for _ in range(N3):
            r = [rng.randint(0, 1) if rng.random() < .4 else 0 for _ in range(3)]; cmds = [design(rng, 3) for _ in range(rng.choice((1, 2)))]
            S = subsets(3); run(3, r, cmds, style, F(1, 4), [(rng.choice(S[3:]), rng.choice(S[:6])) for _ in range(5)])
        print(style, 'n=3 random done', tot, fin, round(time.time() - t0, 1), 's', flush=True)
    # refine the grid
    for _ in range(3):
        cmds = [design(rng, 2), design(rng, 2)]; main, sharp = build(2, [0, 0], cmds)
        for I, G in rng.sample(IG2, 3):
            vals = [phys(2, [0, 0], main, main, I, G, h) for h in (F(1, 2) if all((2 * x).denominator == 1 for c in cmds for x in taus(2, c)) else F(1, 4), F(1, 8), F(1, 16))]
            assert len(set(vals)) == 1 and vals[0] == pstar(2, [0, 0], cmds, I, G), vals
    print('grid pitch 1/4, 1/8, 1/16 give the same values; total', tot, 'games,', fin, 'finite and positive', round(time.time() - t0, 1), 's')
