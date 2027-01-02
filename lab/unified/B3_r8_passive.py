"""R8 check 8. Passive hidden sliders. They move only when frictionless contact pushes them: at every small handle step the
slider vector is projected (least squares) onto the legal set of the new handle position - the catching-up scheme for Moreau's
sweeping process. No adversary, start exactly at the canonical seat. A jam is an end-on face: the next interval carries a
constraint the present slider positions violate by more than 1e-6 units while the handle stands at the common end."""
import random, sys, time
from B3_r8_core import *
def project(v, S):
    lam = [0.0] * len(S)
    for it in range(4000):
        mx = 0.0
        for i, (a, c, b, *_) in enumerate(S):
            r = v[a] - v[c] - b
            if r > 1e-10 or lam[i] > 0:
                nn = (a != 0) + (c != 0); d = max(-lam[i], r / nn)
                if d:
                    lam[i] += d
                    if a: v[a] -= d
                    if c: v[c] += d
                    mx = max(mx, abs(d))
        if mx < 1e-9: return v
    raise RuntimeError('projection did not converge')
def viol(v, S): return max(((v[a] - v[c] - b), nm) for a, c, b, nm in S)
def run(n, r, c, style, q, rng, segments, lean_mode):
    R = Rung(n, r, c, len(strands(n, c['f'])), style, EPS, EG); k, sg = 0, R.seat(q); s = F(0); v = [0.0] * R.N
    for i, t in sg: v[i] = float(U * t)
    f = c['f']; strokes = 0; stops = 0; worst = 0.0; side_lab = q
    def sysat(k, s, rho):
        R.rho = rho; R.base.cache_clear() if False else None
        C, W = R.base(k, s); return C + [R.wallside(x, th, dict(sg)[x], lean, sc) + (nm,) for x, th, lean, sc, nm in W]
    ds = F(1, 16); rho = EG
    for seg in range(segments):
        goal = R.T if seg % 2 == 0 else F(0)
        if seg % 5 == 4: goal = F(rng.randint(0, int(R.T * 16)), 16)
        while s != goal:
            step = 1 if goal > s else -1
            at_node = s == (R.bp[k + 1] if step > 0 else R.bp[k])
            if at_node:
                nb = R.neighbours(k, sg, step)
                if not nb:
                    line = R.bp[k + 1] if step > 0 else R.bp[k]; assert line in R.stop.values(); stops += 1; break
                assert len(nb) == 1; old = sg; sg = nb[0]
                over, nm = viol(v, sysat(k + step, s, rho))
                if over > 1e-6: return ('JAM', float(s), 'right' if step > 0 else 'left', nm, round(over / EPS, 3), 'stroke', strokes + 1)
                k += step; continue
            e = R.bp[k + 1] if step > 0 else R.bp[k]; s2 = s + step * ds
            if (e - s) * step < (s2 - s) * step: s2 = e
            if (goal - s) * step < (s2 - s) * step: s2 = goal
            if lean_mode == 'wander': rho = min(2 * EG, max(0, rho + rng.choice((-4, 0, 4))))
            v = project(v, sysat(k, s2, rho)); s = s2
            assert abs(v[0]) == 0
        if s in (0, R.T):
            strokes += 1
            lab = R.label(tuple((i, t) for i, t in sg)); assert lab is not None
    return ('ran', segments, 'requests', strokes, 'end visits', stops, 'genuine stops')
if __name__ == '__main__':
    t0 = time.time(); rng = random.Random(1)
    c = dict(f={0: 1}, w=F(1), tm={1: F(1, 2)}, tp={0: F(1, 4)}); cyc = dict(f={0: 1, 1: 2, 2: 0}, w=F(1, 2), tm={}, tp={})
    for style in ('drawn', 'repaired'):
        for mode in ('centre', 'wander'):
            for q in (0, 1): print(style, mode, 'a:0->1, label', q, run(2, [0, 1], c, style, q, rng, 2 if style == 'drawn' else 24, mode), round(time.time() - t0, 1), 's', flush=True)
    print('repaired three-cycle', run(3, [0, 1, 1], cyc, 'repaired', 0, rng, 12, 'wander'), round(time.time() - t0, 1), 's')
