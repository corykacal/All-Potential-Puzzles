"""The solids test must notice broken shapes."""
import random
import B3_r8_solids as S
from fractions import Fraction as F
cmds = [dict(f={0: 1}, w=F(1), tm={1: F(1, 2)}, tp={0: F(1, 4)}), dict(f={0: 1, 1: 0}, w=F(1, 2), tm={}, tp={})]
M = S.Machine(2, [0, 1], cmds)
def differs(solids, want, N=6000, seed=1):
    rng = random.Random(seed); bad = []
    for _ in range(N):
        x, y, w, a = M.random_handle(rng)
        lev = rng.choice((0, 1, 0, rng.randint(-32, 32) * F(1, 16))); v = rng.choice((1, -1)) * (lev + rng.choice((-1, 1, 0)) * S.EPS + rng.choice((0, F(1, 1000), -F(1, 1000), -S.EG, S.EG, F(1, 7))))
        if any(S.inside((x, y, v), Q, e) for Q, e in solids) != want(v, x, y, w, a): bad.append((x, y, v, w))
    return bad
wx = lambda v, x, y, w, a: M.want_X(v, x, y, w, a); wy = lambda v, x, y, w, a: M.want_Y(v, x, y, w, a, 1, 1)
X = M.solids_X(); Y = M.solids_Y(1, 1)
print('unbroken', len(differs(X, wx)), len(differs(Y, wy)))
old = S.ramp
def ramp0(x0, x1, y, full, pts):
    Q, e = old(x0, x1, y, full, pts); Q[2] = ((0, -1, 0), -(y - S.EG)); return Q, e
S.ramp = ramp0; b = differs(M.solids_X(), wx); S.ramp = old
print('wall only as wide as the groove (the literal drawing):', len(b), 'mismatches, all at the lower groove edge:', all(any(y == 10 * j - S.EG for j in range(4)) for x, y, v, w in b))
for i in range(len(X)): print('X piece', i, 'removed:', len(differs(X[:i] + X[i + 1:], wx)), end='; ')
print()
print('Y pieces whose removal goes unnoticed:', [i for i in range(len(Y)) if not differs(Y[:i] + Y[i + 1:], wy, 9000)])
