"""Overhand with real eight-sided elbows: which joints can turn, can the ring be closed, and how much room is left?

Run: python overhand_solid.py [bar mm across flats] [lift mm] [start shape] [goal shape]   (one to three minutes)
Twelve mitred elbows, joints in the middle of every arm but the first. A joint is pulled open along its arm by
`lift`, turned half a turn either way, and let go. Everything beyond the joint moves as one rigid piece.
"""
import sys, itertools
from collections import deque
from common import *

UNIT = 9.0
ARMS = "-z6 +x2 -y4 +z4 +y7 -z2 -x5 -y5 +x7 +y2 +z4 -x4".split()
SG = [1 if a[0] == '+' else -1 for a in ARMS]; AX = ['xyz'.index(a[1]) for a in ARMS]; LEN = [int(a[2:]) * UNIT for a in ARMS]; N = len(ARMS)
SNAP = 5.4                                          # straight travel of the head into the tail


def unit(ax, s): v = np.zeros(3); v[ax] = s; return v


def octagon(af):
    r = af / 2 / math.cos(math.pi / 8); return np.array([(r * math.cos(math.pi / 8 + k * math.pi / 4), r * math.sin(math.pi / 8 + k * math.pi / 4)) for k in range(8)])


def elbow(a, la, b, lb, af):
    """Mitred elbow with its corner at the origin: comes in along direction a from -la, leaves along b to lb."""
    def frame(d):                                   # columns: two axes across the bar, then its direction
        k = int(np.argmax(np.abs(d))); p = unit((k + 1) % 3, 1); q = unit((k + 2) % 3, 1)
        if np.dot(np.cross(p, q), d) < 0: p, q = q, p
        return np.stack([p, q, d], 1)
    o = CrossSection([octagon(af)])
    A = o.extrude(la + af).transform(np.hstack([frame(a), (-la * a)[:, None]]))
    B = o.extrude(lb + af).transform(np.hstack([frame(b), (-af * b)[:, None]]))
    n = (a + b) / np.linalg.norm(a + b)             # the mitre plane
    return A.trim_by_plane((-n).tolist(), 0.0) + B.trim_by_plane(n.tolist(), 0.0)


def signs(state):
    s = list(SG); end = SG[0]
    for i in range(1, N):
        if state >> (i - 1) & 1:
            for j in range(i + 1, N):
                if AX[j] != AX[i]: s[j] = -s[j]
            if AX[0] != AX[i]: end = -end
    return s, end


def bodies(state, af, ext=()):
    """Elbows in place. ext = {joint: opening}."""
    ext = dict(ext); s, end = signs(state); d = [unit(AX[i], s[i]) for i in range(N)] + [unit(AX[0], end)]
    c = d[0] * LEN[0] / 2; out = []; joints = {}
    for i in range(N):
        la = LEN[i] / 2; nxt = (i + 1) % N; lb = LEN[nxt] / 2
        out.append(elbow(d[i], la, d[i + 1], lb, af).translate(tuple(c)))
        joints[i + 1] = (c + d[i + 1] * lb, d[i + 1])
        c = c + d[i + 1] * (LEN[nxt] + ext.get(i + 1, 0.0))
    return out, joints, d


def whole(list_): return Manifold.batch_boolean(list_, OpType.Add) if len(list_) > 1 else list_[0]


from manifold3d import OpType


def selfhit(bs, tol=0.5):
    for i in range(len(bs)):
        for j in range(i + 2, len(bs)):
            if overlap(bs[i], bs[j]) > tol: return True
    return False


def turn_ok(state, j, af, lift, hold=None, step=6):
    """Can joint j make a half turn from this shape? hold = another joint held open so the head can slide into the tail."""
    other = state ^ (1 << (j - 1)); ext = {hold: SNAP} if hold else {}
    for st in (state, other):
        for k in (0.5, 1.0):
            if selfhit(bodies(st, af, {**ext, j: lift * k})[0]): return False
    bs, joints, d = bodies(state, af, {**ext, j: lift}); L, Rr = whole(bs[:j]), whole(bs[j:]); at, ax = joints[j]
    for way in (1, -1):
        if all(overlap(L, turn(Rr, ax, way * a, at)) < 0.5 for a in range(step, 180, step)): return True
    return False


def misfit(state):
    s, end = signs(state); p = unit(AX[0], s[0]) * LEN[0] / 2
    for i in range(1, N): p = p + unit(AX[i], s[i]) * LEN[i]
    return np.abs(p + unit(AX[0], end) * LEN[0] / 2).sum(), end == s[0]


if __name__ == '__main__':
    af = float(sys.argv[1]) if len(sys.argv) > 1 else 15.8; lift = float(sys.argv[2]) if len(sys.argv) > 2 else 2.25
    closed = [s for s in range(1 << (N - 1)) if misfit(s) == (0.0, True)]
    span = lambda s: np.linalg.norm(sum(unit(AX[i], signs(s)[0][i]) * LEN[i] for i in range(1, N)) + unit(AX[0], SG[0]) * LEN[0] / 2 + unit(AX[0], signs(s)[1]) * LEN[0] / 2)
    good = [s for s in closed if not selfhit(bodies(s, af)[0])]
    start = max((s for s in range(1 << (N - 1)) if not selfhit(bodies(s, af)[0], 0.5)), key=span) if len(sys.argv) <= 3 else int(sys.argv[3])
    print(f'bar {af} mm, lift {lift} mm: closing shapes {closed}, free of overlap {good}, start shape {start} ({span(start):.0f} mm)', flush=True)
    for goal in (good if len(sys.argv) <= 4 else [int(sys.argv[4])]):
        need = [j for j in range(1, N) if (start ^ goal) >> (j - 1) & 1]; ways = {start: 1}; layer = [start]; tried = 0; blocked = 0
        for depth in range(len(need)):
            nxt = {}
            for s in layer:
                for j in need:
                    if (s ^ goal) >> (j - 1) & 1:
                        t = s ^ (1 << (j - 1)); tried += 1
                        if t == goal:                       # closing turn: some joint parallel to the bite stays open
                            sg = signs(t)[0]; ok = any(turn_ok(s, j, af, lift, p) for p in range(1, N) if p != j and AX[p] == AX[0] and sg[p] != sg[0])
                        else: ok = not selfhit(bodies(t, af)[0]) and turn_ok(s, j, af, lift)
                        if ok: nxt[t] = nxt.get(t, 0) + ways[s]
                        else: blocked += 1
            ways.update(nxt); layer = list(nxt)
            if not layer: break
        n = ways.get(goal, 0) if layer else 0
        print(f'  to shape {goal}: joints {need}, {tried} turns tried, {blocked} blocked, {n} of {math.factorial(len(need))} orders work'
              + (f' (1 in {math.factorial(len(need)) / n:.0f})' if n else ''), flush=True)
