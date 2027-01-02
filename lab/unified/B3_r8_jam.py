"""R8 check 4. The no-jam rule.
(a) For every reachable cell of a rung list the faces that a handle push can meet END-ON: the next interval carries a
    constraint that some hidden position of the present fibre violates. Such a face is vertical in the handle direction, so its
    normal has no component on any hidden slider and a frictionless push cannot move the slider out of the way.
(b) Strict interior: at every reachable cell the system stays feasible when every bound is tightened by one integer unit
    (eps/32). Then no directed cycle of constraints is tight, so no set of frictionless contact forces balances on the hidden
    sliders (Lemma J of the review).
(c) The game of check 3 when nature may also hold the handle at any face met end-on (rule FR)."""
import sys, random, itertools, time
from B3_r8_core import *
from B3_r8_kinematics import injections
from B3_r8_game import design, build
def faces(R):
    f = R.f; inv = {v: k for k, v in f.items()}; table = {}; strict = True; cells = set()
    for side in (0, 1):
        for q in range(R.n):
            seen, _ = R.explore(q, side)
            for k, sg in seen: cells.add((k, sg, (side, q)))
    for k, sg, who in cells:
        for s in (R.bp[k], R.bp[k + 1]):
            S = R.system(k, s, dict(sg))
            strict &= R.feasible([(u, v, b - 1, nm) for u, v, b, nm in S])
        for step in (1, -1):
            if not 0 <= k + step < R.m: continue
            s = R.bp[k + 1] if step > 0 else R.bp[k]
            for nm, over in R.blunt(k, sg, step): table.setdefault((s, step, nm), [set(), 0]); table[s, step, nm][0].add(who); table[s, step, nm][1] = max(table[s, step, nm][1], over or 0)
    return table, strict
if __name__ == '__main__':
    c = dict(f={0: 1}, w=F(1), tm={1: F(1, 2)}, tp={0: F(1, 4)})
    for style in ('drawn', 'repaired'):
        R = Rung(2, [0, 1], c, 4, style, EPS, EG)      # handle on the centre line of the groove
        tab, strict = faces(R)
        print('===', style, ': n=2, a:0->1, t(1)=1/2, t\'(0)=1/4, readings 0,1, one spare slot, centre line. T =', R.T, 'stops', {str(k): str(v) for k, v in R.stop.items() if v})
        print('    strict interior everywhere:', strict)
        for (s, step, nm), (who, over) in sorted(tab.items(), key=lambda x: (-x[0][1], x[0][0] * x[0][1], x[0][2])):
            print('   ', 'right' if step > 0 else 'left ', 'at s =', str(s).rjust(5), nm.ljust(20), 'overshoot %.2f eps' % over if nm != 'GENUINE STOP' else '', ' labels', ' '.join(sorted(('L' if a == 0 else 'R') + str(b) for a, b in who)))
    t0 = time.time(); rng = random.Random(4); cnt = 0
    for n, N in ((1, 6), (2, 30), (3, int(sys.argv[1]) if len(sys.argv) > 1 else 6)):
        for _ in range(N):
            c = design(rng, n); r = [rng.randint(0, 1) for _ in range(n)]
            for rho in (0, EG, 2 * EG):
                tab, strict = faces(Rung(n, r, c, 2 * n, 'repaired', EPS, rho)); cnt += 1
                assert strict and all(nm == 'GENUINE STOP' for _, _, nm in tab), (c, r, tab)
    print('repaired shapes: strict interior and no end-on face except genuine stops in', cnt, 'rungs', round(time.time() - t0, 1), 's')
    rng = random.Random(9); inf = same = pos = 0
    for _ in range(12):
        r = [0, 0]; cmds = [design(rng, 2), design(rng, 2)]
        for I, G in ((frozenset({0, 1}), frozenset({0})), (frozenset({0, 1}), frozenset({1})), (frozenset({0}), frozenset({1})), (frozenset({1}), frozenset({0}))):
            v = pstar(2, r, cmds, I, G)
            slots = max(len(strands(2, x['f'])) for x in cmds)
            dr = [Rung(2, r, x, slots, 'drawn', EPS, EG) for x in cmds]; re = [Rung(2, r, x, slots, 'repaired', EPS, EG) for x in cmds]
            a = phys(2, r, dr, dr, I, G, nature='FR'); b = phys(2, r, re, re, I, G, nature='FR')
            assert b == v, (v, b); same += 1
            if 0 < v < INF: pos += 1; inf += a == INF
    print('rule FR: repaired shapes give the P* value in', same, 'of', same, 'games; shapes as drawn give no finite guarantee in', inf, 'of the', pos, 'games with a finite positive P* value', round(time.time() - t0, 1), 's')
