"""R8 check 6, driver. Exports one rung to tables and runs the lattice flood fill of r8_brute.cpp.
rails='one' drops the barred sliders, which for a constant reading touch nothing but each other."""
import subprocess, sys
from B3_r8_core import *
H = 8      # handle pitch 1/8
def export(R, rails, path, starts):
    keep = [i for i in range(1, R.N) if rails == 'two' or R.var[i - 1][0] in 'xyd']; new = {0: 0, **{v: j + 1 for j, v in enumerate(keep)}}
    Gm = int(R.T * H); out = [f"{len(keep)} {Gm} 3 {len(starts)}", "0 16 32"]
    def iv(g): s = F(2 * g + 1, 2 * H); return next(k for k in range(R.m) if R.bp[k] < s < R.bp[k + 1])
    def sysat(k, s):
        C, W = R.base(k, s)
        return ({(u, v): b for u, v, b, _ in C if u in new and v in new}, {(v, name): (int(th * sc * U), int(lean), int(v <= 2 * R.n)) for v, th, lean, sc, name in W if v in new})
    def dump(S):
        C, W = S; out.append(f"{len(C)} {len(W)}")
        for (u, v), b in C.items(): out.append(f"{new[u]} {new[v]} {b}")
        for (v, _), (th, lean, isx) in W.items(): out.append(f"{new[v]} {th} {lean} {isx}")
    Rr = [sysat(iv(g), F(g, H)) for g in range(Gm)]; Ll = [None] + [sysat(iv(g - 1), F(g, H)) for g in range(1, Gm + 1)]
    for g in range(Gm + 1):
        if g == 0: dump(Rr[0]); continue
        if g == Gm: dump(Ll[Gm]); continue
        (c1, w1), (c2, w2) = Ll[g], Rr[g]
        dump(({k: max(c1[k], c2[k]) for k in c1 if k in c2}, {k: min(w1[k], w2[k]) for k in w1 if k in w2}))
    for g in range(Gm): dump(Rr[g])
    for g in range(1, Gm + 1): dump(Ll[g])
    for side, q in starts:
        sg = dict(R.seat(q)); out.append(str(0 if side == 0 else Gm)); out.append(' '.join(str(U * sg.get(v, 0)) for v in keep))
    open(path, 'w').write('\n'.join(out))
def go(title, n, r, c, rails, style, edge=0, starts=None, slots=None):
    slots = slots or len(strands(n, c['f'])); R = Rung(n, r, c, slots, style, EPS, 2 * EG)
    starts = starts or [(a, q) for a in (0, 1) for q in range(n)]
    export(R, rails, '/tmp/r8_tab.txt', starts)
    print('##', title, '|', style, '| T =', R.T, 'stops', {str(k): float(v) for k, v in R.stop.items() if v}, '| literal groove-edge slit' if edge else '')
    print(subprocess.run(['/tmp/r8_brute', '/tmp/r8_tab.txt', str(edge)], capture_output=True, text=True, timeout=500).stdout, flush=True)
if __name__ == '__main__':
    e = dict(f={}, w=F(1), tm={0: F(1, 2)}, tp={0: F(1, 4)}); i = dict(f={0: 0}, w=F(1), tm={}, tp={})
    p = dict(f={0: 1}, w=F(1), tm={1: F(1, 2)}, tp={0: F(1, 4)}); s3 = dict(f={0: 1, 1: 2, 2: 0}, w=F(1, 2), tm={}, tp={})
    for style in (sys.argv[1:] or ('drawn', 'repaired')):
        go('n=1, empty command, all 7 sliders', 1, [0], e, 'two', style)
        go('n=1, identity, all 5 sliders', 1, [0], i, 'two', style)
        go('n=2, a:0->1, one rail, 6 sliders', 2, [0, 0], p, 'one', style)
    go('n=3, three-cycle, one rail, 7 sliders', 3, [0, 0, 0], s3, 'one', 'repaired')
    if 'repaired' not in sys.argv[1:]: go('n=2, a:0->1, one rail', 2, [0, 0], p, 'one', 'drawn', edge=1, starts=[(0, 0)])
