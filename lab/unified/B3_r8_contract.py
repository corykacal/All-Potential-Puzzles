"""R8 check 5. The bounce-only contract (success w, blocked attempt beta, reported, nothing else) IS realizable for every
w <= beta <= 2w.  Gadget for one command f with bounce prices bp (forward) and bm (backward), all in [w,2w]:
 S = old states; left states hat_q, lb_q; right states chk_q, rb_q (q in S); the display shows r on S and only the class elsewhere.
   A : hat_q <- q                     free      B : chk_q -> q                     free
   M : hat_q -> chk_f(q) (q in dom f), hat_q -> rb_q (q not in dom f), lb_q -> chk_q (q not in im f)      price w
       lb_q (q in im f) is stopped after the full w from the left, rb_q (q in dom f) after the full w from the right
   R : rb_q -> q (all q)  price bp-w     R': lb_q -> q (all q)  price bm-w
 every other blocked push stops at depth 0.
The P* value of the gadget puzzle is compared with the contract for random puzzles, by two solvers."""
import sys, random, importlib.util, time
from B3_r8_core import *
from B3_r8_kinematics import injections
def gadget(n, r, cmds, beta):
    """returns (N, reading, commands) ; cmds: list of (f,w)"""
    N = n; rd = [('S', x) for x in r]; out = []
    def block(kind):
        nonlocal N
        ids = {q: N + q for q in range(n)}; N += n; rd.extend([kind] * n); return ids
    parts = []
    for a, (f, w) in enumerate(cmds): parts.append((block(('L', a)), block(('L', a)), block(('R', a)), block(('R', a))))
    for a, (f, w) in enumerate(cmds):
        hat, lb, chk, rb = parts[a]; im = set(f.values()); dom = set(f); w = F(w)
        A = {q: hat[q] for q in range(n)}; Bm = {chk[q]: q for q in range(n)}
        M = {hat[q]: (chk[f[q]] if q in dom else rb[q]) for q in range(n)}; M.update({lb[q]: chk[q] for q in range(n) if q not in im})
        Rb = {rb[q]: q for q in range(n)}; Rl = {lb[q]: q for q in range(n)}
        for g, pr in ((A, F(0)), (Bm, F(0)), (M, w), (Rb, F(beta[a, 1]) - w), (Rl, F(beta[a, -1]) - w)):
            tm = {x: F(0) for x in range(N) if x not in g}; tp = {x: F(0) for x in range(N) if x not in g.values()}
            if g is M:
                for q in im: tm[lb[q]] = w
                for q in dom: tp[rb[q]] = w
            out.append(dict(f=g, w=pr, tm=tm, tp=tp))
    return N, rd, out
spec = importlib.util.spec_from_file_location('author_games', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'B3_check_games.py')); ag = importlib.util.module_from_spec(spec); spec.loader.exec_module(ag)
def author_pstar(n, r, cmds, I, G): return ag.pstar(n, [(c['f'], c['w']) for c in cmds], r, set(I), G, [(c['tm'], c['tp']) for c in cmds])
if __name__ == '__main__':
    t0 = time.time()
    # the note's example with the bounce price of a raised from 1/2 to 1 = w
    fs = [({0: 2}, 1), ({0: 3}, 1), ({1: 4}, 1)]; I, G = frozenset({0, 1}), frozenset({3, 4})
    for ba in (F(1), F(5, 4), F(3, 2), F(2)):
        beta = {(a, s): F(2) for a in range(3) for s in (1, -1)}; beta[0, 1] = ba
        plain = [dict(f=f, w=F(w), tm={q: (ba / 2 if a == 0 else F(1)) for q in range(5) if q not in f}, tp={q: F(1) for q in range(5) if q not in f.values()}) for a, (f, w) in enumerate(fs)]
        N, rd, cm = gadget(5, [0] * 5, fs, beta)
        print('bounce price of a =', ba, '| contract', bounce(5, [0] * 5, [dict(f=f, w=w) for f, w in fs], I, G, beta), '| one-rung P* with t=beta/2', pstar(5, [0] * 5, plain, I, G),
              '| gadget P*', pstar(N, rd, cm, I, G), '(author solver', author_pstar(N, rd, cm, I, G), ')')
    rng = random.Random(3); tot = fin = dif = 0
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 300):
        n = rng.randint(2, 4); k = rng.randint(1, 3 if n < 4 else 2); inj = list(injections(n))
        fs = [(rng.choice(inj), rng.randint(1, 3)) for _ in range(k)]; r = [rng.randint(0, 1) if rng.random() < .5 else 0 for _ in range(n)]
        beta = {(a, s): fs[a][1] * (1 + F(rng.randint(0, 4), 4)) for a in range(k) for s in (1, -1)}
        I = frozenset(rng.sample(range(n), rng.randint(2, n))); G = frozenset(rng.sample(range(n), rng.randint(1, n - 1)))
        b = bounce(n, r, [dict(f=f, w=w) for f, w in fs], I, G, beta); N, rd, cm = gadget(n, r, fs, beta); v = pstar(N, rd, cm, I, G)
        assert v == b, (n, r, fs, beta, I, G, b, v)
        if tot % 10 == 0: assert author_pstar(N, rd, cm, I, G) == b
        plain = [dict(f=f, w=F(w), tm={q: beta[a, 1] / 2 for q in range(n) if q not in f}, tp={q: beta[a, -1] / 2 for q in range(n) if q not in f.values()}) for a, (f, w) in enumerate(fs)]
        dif += pstar(n, r, plain, I, G) < b; tot += 1; fin += 0 < b < INF
    print(tot, 'random puzzles with bounce prices in [w,2w]: gadget value = contract value;', fin, 'finite and positive; the one-rung P* was strictly cheaper in', dif, '|', round(time.time() - t0, 1), 's')
    # below w: the best a realization can do in the example is 2*beta+1, and it is attained
    for bq in (F(1, 4), F(1, 2), F(3, 4)):
        # a split as M1 (price beta, everybody passes) then a free test, then the rest; blocked labels go home for free
        n = 5; st = {}; names = []
        def new(k, d): names.append(d); st[k] = len(names) - 1
        for q in range(5): new(('S', q), 'S')
        for q in range(5): new(('m', q), 'm')           # middle after paying beta
        for q in range(5): new(('z', q), 'm')           # decoy middle states reached by the free way home, for allowed labels
        S = lambda q: st['S', q]
        M1 = {S(q): st['m', q] for q in range(5)}; M2 = {st['m', 0]: S(2)}
        H = {S(q): (st['m', q] if q != 0 else st['z', 0]) for q in range(5)}
        def mk(g, w, full=()):          # 'full' = stopped only after the whole price when pushed backwards
            return dict(f=g, w=F(w), tm={x: F(0) for x in range(15) if x not in g}, tp={x: (F(w) if x in full else F(0)) for x in range(15) if x not in g.values()})
        cm = [mk(M1, bq, full=(st['z', 0],)), mk(M2, 1 - bq), mk(H, 0),
              dict(f={0: 3}, w=F(1), tm={x: F(1) for x in range(15) if x != 0}, tp={x: F(1) for x in range(15) if x != 3}),
              dict(f={1: 4}, w=F(1), tm={x: F(1) for x in range(15) if x != 1}, tp={x: F(1) for x in range(15) if x != 4})]
        print('bounce price', bq, '< w: contract value 3, this realization', pstar(15, names, cm, frozenset({0, 1}), frozenset({3, 4})), '= 2*beta+1, one-rung P* gives beta+1 =', bq + 1)
