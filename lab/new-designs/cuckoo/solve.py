"""Cuckoo: the rule and the numbers. Run: python3 -B solve.py        (about a minute)
Position = (hour 0..11, left weight 1..3, pendulum L/C/R, right weight 1..3). 1 = weight down, tip in the outer lane. 3 = up, inner lane.
One move = one push: turn the hand as far as you like one way, slide one weight, or swing the pendulum."""
import sys, math
sys.path.insert(0, __import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import explore, careless, np
from shapely.geometry import Point, LineString, box as rect
from shapely import affinity
R = (0, 49, 39, 30); X = 26; Y = (0,)+tuple(-math.sqrt(r*r-X*X) for r in R[1:])      # lane radii, rods at x=-26 and +26, tip heights
PEG, PIV, YB, RB = 3.0, (0, -72), -132, 17                                             # tip radius, pendulum pivot, bob centre and radius
HW, HH = 12, 24; BOT = YB-.5-Y[1]                                                      # weight half width, height, bottom edge = tip height + BOT
SWING = 15
# walls on the dial: marks between two hours in lane 1, 2, 3 and arcs between two lanes
BOARD = dict(marks={1: [], 2: [2, 5], 3: [0, 2, 7]}, arcs={1: [1, 2, 10], 2: [3, 4, 9, 11]}); START = (5, 2, "C", 3)
MU = {1: 15, 2: 0, 3: 15}; HALF = {1: 4.5, 2: 4, 3: 4}; ARC = {1: (44, -15), 2: (34.5, 0)}
def pt(r, a): return (r*math.sin(math.radians(a)), r*math.cos(math.radians(a)))
def walls(board=BOARD):
    """Centre lines and half widths, dial at twelve, angles clockwise from the hand."""
    w = [(("mark", l, k), LineString([pt(R[l]-HALF[l]+1.5, 30*k+MU[l]), pt(R[l]+HALF[l]-1.5, 30*k+MU[l])]), 1.5) for l in (1, 2, 3) for k in board["marks"][l]]
    return w+[(("arc", l, k), LineString([pt(ARC[l][0], 30*k+ARC[l][1]+d) for d in range(0, 31, 2)]), 1.0) for l in (1, 2) for k in board["arcs"][l]]
kL, kR = {1: 6, 2: 7, 3: 7}, {1: 4, 2: 4, 3: 3}; qL, qR = {1: 7, 2: 7}, {1: 5, 2: 4}
def room(a, p, b, bob=True):
    if not bob: return True
    return a == 3 if p == "L" else b == 3 if p == "R" else a >= 2 and b >= 2
def rules(board=BOARD, ratchet=True, release=True, bob=True, through=False):
    M, A = ({l: set(v) for l, v in board[k].items()} for k in ("marks", "arcs"))
    def click(h, a, b): return (kL[a]-h) % 12 not in M[a] and (kR[b]-h) % 12 not in M[b]       # may the dial pass from h to h+1
    def moves(s):
        h, a, p, b = s; out = []
        if h == 0 and not through: return out
        for d in (1, -1):
            if d < 0 and ratchet and not (release and p == "L"): continue
            g = h
            for _ in range(11):
                if (d < 0 and g == 1) or not click(g if d > 0 else (g-1) % 12, a, b): break
                g = (g+d) % 12; out.append((("hand on to " if d > 0 else "hand BACK to ")+str(g or 12), (g, a, p, b)))
                if g == 0: break
        for side in (0, 1):
            for d in (1, -1):
                v = [a, b]; q = (qL, qR)[side]
                while 1 <= v[side]+d <= 3 and (min(v[side], v[side]+d) and (q[min(v[side], v[side]+d)]-h) % 12 not in A[min(v[side], v[side]+d)]):
                    v[side] += d
                    if not room(v[0], p, v[1], bob): break
                    out.append((("left", "right")[side]+" weight to "+("", "bottom", "middle", "top")[v[side]], (h, v[0], p, v[1])))
        for d in (1, -1):
            i = "LCR".index(p)
            while 0 <= i+d <= 2 and room(a, "LCR"[i+d], b, bob): i += d; out.append(("pendulum to "+"LCR"[i], (h, a, "LCR"[i], b)))
        return out
    return moves
goal = lambda s: s[0] == 0
def short(start=START, **k): return explore(start, rules(**k), goal).get("shortest")
def fine(start=START, board=BOARD, slop=0.0, deg=2, dy=1.0, dp=3, verbose=False):
    """The same with real outlines and free stops anywhere: dial in 2 degree steps, weights in 1 mm steps, pendulum in 3 degree steps.
    Counts strokes (one part, one direction). slop makes tips, bob and weights smaller, as loose prints would be."""
    ys = np.arange(Y[1], Y[3]+.01, (Y[3]-Y[1])/round((Y[3]-Y[1])/dy)); ps = np.arange(-SWING, SWING+.1, dp); N = 360//deg; W = walls(board)
    def table(side):
        t = np.ones((N, len(ys)), bool)
        for i in range(N):
            for j, y in enumerate(ys):
                q = affinity.rotate(Point(side*X, y), i*deg, origin=(0, 0))                       # the tip as seen from the dial
                t[i, j] = all(g.distance(q) >= PEG+w-slop for _, g, w in W)
        return t
    def bob(side):
        t = np.ones((len(ys), len(ps)), bool)
        for i, y in enumerate(ys):
            r = rect(side*X-HW, y+BOT, side*X+HW, y+BOT+HH).buffer(-3).buffer(3)
            for j, p in enumerate(ps):                                                             # p>0 swings the bob to the left
                L = PIV[1]-YB; c = Point(-L*math.sin(math.radians(p)), PIV[1]-L*math.cos(math.radians(p))); t[i, j] = r.distance(c) >= RB-slop
        return t
    TL, TR, BL, BR = table(-1), table(1), bob(-1), bob(1)
    ok = TL[:, :, None, None] & TR[:, None, :, None] & BL[None, :, None, :] & BR[None, None, :, :]
    near = lambda y: int(np.argmin(abs(ys-y))); h, a, p, b = start
    seen = np.zeros_like(ok); seen[h*30//deg, near(Y[a]), near(Y[b]), {"L": len(ps)-1, "C": len(ps)//2, "R": 0}[p]] = True
    assert (seen & ok).any(), "start pose touches"
    lift = len(ps)-1; per = 30//deg
    for n in range(1, 60):
        new = seen.copy()
        f = seen.copy()
        for _ in range(N):                                                                         # hand on
            g = np.roll(f, 1, 0) & ok & ~f; g[0] &= False | ok[0]
            if not g.any(): break
            f |= g; f[1:per//2] &= seen[1:per//2]                                                  # the gate has dropped at twelve
        new |= f; f = seen.copy()
        for _ in range(N):                                                                         # hand back: to the last click, or freely with the pendulum left
            g = np.roll(f, -1, 0) & ok & ~f; block = np.zeros_like(g); idx = np.arange(per-1, N, per); block[idx, ...] = True; block[idx, :, :, lift] = False
            block[:per] = True; g &= ~block
            if not g.any(): break
            f |= g
        new |= f
        for ax in (1, 2, 3):
            for d in (1, -1):
                f = seen.copy()
                for _ in range(ok.shape[ax]):
                    g = np.roll(f, d, ax); sl = [slice(None)]*4; sl[ax] = 0 if d > 0 else -1; g[tuple(sl)] = False; g &= ok & ~f
                    if not g.any(): break
                    f |= g
                new |= f
        if new[0].any(): return n
        if (new == seen).all(): return None
        seen = new
if __name__ == "__main__":
    r = explore(START, rules(), goal); print({k: v for k, v in r.items() if k[0] != "_" and k not in ("route", "hardest_start")})
    for i, m in enumerate(r["route"], 1): print("%2d %s" % (i, m))
    print("careless median", careless(START, rules(), goal))
    print("hand free to turn back:", short(ratchet=False), "| ratchet without release:", short(release=False), "| no pendulum bob:", short(bob=False))
    for k in ("marks", "arcs"):
        for l, v in BOARD[k].items():
            for w in v:
                b = {q: {m: [x for x in u if (q, m, x) != (k, l, w)] for m, u in BOARD[q].items()} for q in BOARD}; print("  without", k, l, w, "->", short(board=b))
    win = (0,)+ [s for s in [START]][0][1:]
    ends = [t for s in r["_edges"] for _, t in r["_edges"][s] if t[0] == 0]; back = [explore(e, rules(through=True), lambda s: s == START).get("shortest") for e in set(ends)]
    print("setting up again from twelve:", back)
    print("other starts, weights 2 and 3, pendulum middle, hour: pushes ", {h: short((h, 2, "C", 3)) for h in range(1, 12)})
    print("real outlines, free stops:", fine(), " loose by 0.4 mm:", fine(slop=.4))
