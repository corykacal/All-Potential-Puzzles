"""Bone Grip: the rule, measured. Run: python3 solve.py      (needs gcc for the fine check)
Sizes in mm. Each fingertip moves on a straight line away from the wrist, x fixed, y = 20 + 9*level, level 4 = clear of the cuff.
The cuff turns in steps of 12 degrees. A tip and a stud collide when their centres are closer than the sum of their radii (7)."""
import sys, math, random
sys.path.insert(0, __import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import explore, careless
X = [-27, -9, 9, 27]; NC = 30; LV = 5; SUB = 4
STUDS = [(36.2,341.6),(43.4,322.8),(37.1,37.1),(41.8,261.1),(44.0,277.3),(35.2,198.8)]      # radius, angle on the cuff
def table(studs, R):
    def free(i, y, c):
        for r, a in studs:
            b = math.radians(a+12*c)
            if (r*math.sin(b)-X[i])**2+(r*math.cos(b)-y)**2 < R*R: return False
        return True
    turn = {(i,a,c): all(free(i, 20+9*a, c+u/SUB) for u in range(SUB+1)) for i in range(4) for a in range(LV) for c in range(NC)}
    pull = {(i,a,c): all(free(i, 20+9*(a+u/SUB), c) for u in range(SUB+1)) for i in range(4) for a in range(LV-1) for c in range(NC)}
    return turn, pull
class Game:
    def __init__(s, studs=STUDS, R=7.0, slack=1): s.turn, s.pull = table(studs, R); s.slack = slack
    def drag(s, a, k, d):
        """Move finger k one level, d=+1 out or -1 in. Neighbours that lag more than the slack come along."""
        mv = {k}
        for _ in range(3):
            for i in range(3):
                u = a[i]+d*(i in mv); v = a[i+1]+d*(i+1 in mv)
                if abs(u-v) > s.slack: mv |= {i, i+1}
        return mv
    def step(s, st, m):
        """One click. m = ('cuff',d) or (finger,d). Returns the new state or None when something blocks."""
        a, c = st; k, d = m
        if k == "cuff":
            e = c if d > 0 else (c-1) % NC
            return (a, (c+d) % NC) if all(s.turn[i,a[i],e] for i in range(4)) else None
        mv = s.drag(a, k, d); b = tuple(a[i]+d*(i in mv) for i in range(4))
        if min(b) < 0 or max(b) >= LV or not all(s.pull[i,min(a[i],b[i]),c] for i in mv): return None
        return (b, c)
    def strokes(s, st):
        """One stroke: push one thing one way as far as you like."""
        seen = set()
        for m in [("cuff",1),("cuff",-1)]+[(k,d) for k in range(4) for d in (1,-1)]:
            t = st; n = 0
            while n < NC:
                t = s.step(t, m); n += 1
                if t is None: break
                if t != st and t not in seen: seen.add(t); yield (*m, n), t
    def clicks(s, st):
        for m in [("cuff",1),("cuff",-1)]+[(k,d) for k in range(4) for d in (1,-1)]:
            t = s.step(st, m)
            if t: yield m, t
WIN = lambda s: min(s[0]) == LV-1
START = ((0,0,0,0), 0)
def best(studs=STUDS, R=7.0, slack=1):
    r = explore(START, Game(studs, R, slack).strokes, WIN); return r["shortest"]
def report(studs=STUDS, tries=100):
    g = Game(studs); r = explore(START, g.strokes, WIN); q = explore(START, g.clicks, WIN); far = r["_far"]; ed = r["_edges"]
    s = START; path = [s]; opts = []; wrong = []
    for lab in r["route"]:
        dirs = {}
        for l, t in ed[s]: dirs.setdefault(l[:2], []).append(far.get(t, 999))
        opts.append(len(dirs)); wrong.append(sum(min(v) >= far[s] for v in dirs.values()))
        s = dict((l, t) for l, t in ed[s])[lab]; path.append(s)
    back = sum(1 for l in r["route"] if l[0] != "cuff" and l[1] < 0)
    return dict(strokes=r["shortest"], clicks=q["shortest"], positions=r["states"], dead=r["dead"], answers=r["shortest_solutions"], inward=back,
        fingers=sum(l[0] != "cuff" for l in r["route"]), choices=round(sum(opts)/len(opts),1), real=sum(o >= 3 for o in opts), lure=round(sum(wrong)/len(wrong),1),
        random=careless(START, g.strokes, WIN, tries, 20000), hardest=r["hardest"], route=r["route"], path=path)
def eager(studs=STUDS, tries=40, cap=3000, seed=3):
    """A hasty player: pulls a finger outward whenever one can move out, else turns the cuff or backs off at random. Median strokes."""
    g = Game(studs); rnd = random.Random(seed); res = []
    for _ in range(tries):
        s = START; n = 0
        while not WIN(s) and n < cap:
            o = list(g.strokes(s)); out = [t for l, t in o if l[0] != "cuff" and l[1] > 0]
            s = rnd.choice(out) if out and rnd.random() < .8 else rnd.choice(o)[1]; n += 1
        res.append(n)
    res.sort(); return res[len(res)//2]
def fine(F, G, R=7.0, studs=STUDS):
    """Same search with stops between the clicks, F per 9 mm and G per 12 degrees."""
    import subprocess, os
    here = os.path.dirname(os.path.abspath(__file__)); exe = "/tmp/bonegrip_fine"
    subprocess.run(["gcc","-O3","-o",exe,here+"/fine.c","-lm"], check=True)
    return subprocess.run([exe,str(F),str(G),str(R)]+[str(v) for s in studs for v in s], capture_output=True, text=True).stdout.split()
if __name__ == "__main__":
    r = report(); print({k: v for k, v in r.items() if k not in ("route","path")}); print("hasty player, median strokes", eager())
    for l, s in zip(r["route"], r["path"][1:]): print("  cuff %+d" % (l[1]*l[2]) if l[0] == "cuff" else "  finger %d %s %d" % (l[0]+1, "out" if l[1] > 0 else "in", l[2]), s)
    print("link between fingers removed:", best(slack=9), " studs removed:", best(studs=[]))
    for k in range(len(STUDS)): print("without stud", k, best(STUDS[:k]+STUDS[k+1:]))
    for R in (6.0, 6.5, 7.5, 8.0): print("tip+stud radius sum %.1f:" % R, best(R=R))
    for F, G, R in ((2,2,7.0),(3,4,7.0),(3,4,6.0),(3,4,8.0)): print("stops between clicks, %d per level and %d per 12 degrees, radius sum %.1f: strokes, positions" % (F,G,R), fine(F,G,R))
