# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys
sys.path.insert(0, ".")
from collections import deque
from lab import ball_card as bc
from lab.test_ball_card import some_moves
b = bc.Box(**eval(sys.argv[1])); m = some_moves(b)
files = {k: bc.read_stl(bc.stl_bytes(T, k)) for k, T in bc.parts(b, m).items()}
R = bc.Rooms(b, *bc.assemble(b, files))
import bisect
def node(x, y, z):
    c = int((x - R.X0) // R.a) * R.ny + int((y - R.Y0) // R.a)
    for k in range(R.first[c], R.first[c + 1]):
        if R.free[k][0] - .01 <= z <= R.free[k][1] + .01: return k
col = lambda k: bisect.bisect_right(R.first, k) - 1
def nb(k):
    c = col(k); i, j = divmod(c, R.ny)
    door = round((b.y(0) - R.Y0) / R.a)
    for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        I, J = i + di, j + dj
        if not (0 <= I < R.nx and 0 <= J < R.ny): continue
        if dj and max(j, J) == door and R.X0 + (i + 1) * R.a > b.xr - b.r: continue
        d = I * R.ny + J
        for q in range(R.first[d], R.first[d + 1]):
            if R.free[k][0] <= R.free[q][1] and R.free[q][0] <= R.free[k][1]: yield q
def path(s, t):
    pre = {s: None}; Q = deque([s])
    while Q:
        k = Q.popleft()
        if k == t: break
        for q in nb(k):
            if q not in pre: pre[q] = k; Q.append(q)
    else: return None
    out = []
    while t is not None: out.append(t); t = pre[t]
    return out[::-1]
mid = (b.gx0 + b.gx1) / 2
low = [node(mid, b.y(j) + b.low / 2, b.r + 10) for j in range(b.n)]
for j in range(b.n - 1):
    P = path(low[j], 0)
    if P is None: print(j, "closed"); continue
    pts = [(R.X0 + (col(k) // R.ny + .5) * R.a, R.Y0 + (col(k) % R.ny + .5) * R.a, R.free[k]) for k in P]
    print(j, "leaks, length", len(P)); last = None
    for x, y, f in pts[:: max(1, len(pts) // 14)]: print("   %.1f %.1f  %.1f..%.1f" % (x / 100, y / 100, f[0] / 100, f[1] / 100))
    break
print("xl %.1f gx0 %.1f gx1 %.1f xr %.1f W %.1f gy0 %.1f gy1 %.1f yb %.1f D %.1f" % tuple(v / 100 for v in (b.xl, b.gx0, b.gx1, b.xr, b.W, b.gy0, b.gy1, b.yb, b.D)))
