"""Two Hearts' Wall: full search. Four bolts ride in slots through a wall. Each bolt has a blade in front and a blade behind.
Run: python3 solve.py [board number]. Grid 11 by 8 cells, seen from the front. Heart window: columns 4-6, rows 3-5."""
import sys, json, os
sys.path.insert(0, __import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import explore, careless
WIN = {(x, y) for x in (4, 5, 6) for y in (3, 4, 5)}
BOARDS = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "boards.json")))
def cells(s, arm, p):
    """Cells of one blade with the bolt at stop p. s = [vertical?, x, y, stops, front blade, back blade]."""
    o, x, y = s[:3]; put = lambda u, v: (x+v, y+u) if o else (x+u, y+v)
    lo, hi = -arm[0], 2+arm[1]; out = {put(p+u, 0) for u in range(lo, hi)}
    for at, n in ((lo, arm[2]), (hi-1, arm[3])): out |= {put(p+at, k if n > 0 else -k) for k in range(1, abs(n)+1)}
    return frozenset(out)
class Board:
    def __init__(self, s, sides=(0, 1), drop=None):
        self.s, self.n = s, len(s); self.sides = sides
        self.c = [[[cells(b, b[4+side], p) for side in (0, 1)] for p in range(b[3])] for b in s]
        self.drop = drop                                   # (i, j, side): forget that contact
    def hits(self, v):                                     # pairs that overlap, with the side where they do
        return [(i, j, k) for i in range(self.n) for j in range(i) for k in self.sides
                if (i, j, k) != self.drop and self.c[i][v[i]][k] & self.c[j][v[j]][k]]
    def moves(self, v):
        for i in range(self.n):
            for d in (-1, 1):
                p = v[i]+d
                while 0 <= p < self.s[i][3]:
                    w = v[:i]+(p,)+v[i+1:]
                    if self.hits(w): break
                    yield (i, p), w
                    p += d
    def clear(self, v, side): return not any(self.c[i][v[i]][side] & WIN for i in range(self.n))
    def start(self, code):
        v = []
        for b in self.s: v.append(code % b[3]); code //= b[3]
        return tuple(v)
def report(b, quiet=False):
    B = Board(b["s"]); s0 = B.start(b["start"]); mine = lambda v: B.clear(v, 0)
    r = explore(s0, B.moves, mine); E = r["_edges"]; far = r["_far"]
    back = [v for v in E if B.clear(v, 1)]; front = [v for v in E if mine(v)]
    both = [v for v in back if B.clear(v, 0)]
    out = dict(states=r["states"], shortest=r["shortest"], ways=r.get("shortest_solutions"), branching=r["branching"], open_behind=len(back), open_in_front=len(front), both=len(both),
               least=min(far[v] for v in back), careless=careless(s0, B.moves, mine, 200))
    v, route = s0, []; choices = 0
    for lab in r["route"]:
        opts = {w for l, w in E[v]}; choices += len({w for w in opts if not route or w != route[-1][2]}) >= 3
        route.append((lab, B, v)); v = dict(E[v])[lab]
    out["steps_with_3_or_more_options"] = choices
    for name, sides in (("front_contacts_only", (0,)), ("back_contacts_only", (1,))):
        C = Board(b["s"], sides); out[name] = explore(s0, C.moves, mine)["shortest"]
    drops = {}; 
    for i in range(B.n):
        for j in range(i):
            for k in (0, 1):
                C = Board(b["s"], drop=(i, j, k)); q = explore(s0, C.moves, mine)["shortest"]
                if q != r["shortest"]: drops["%d-%d %s" % (i, j, "front back".split()[k])] = q
    out["without_contact"] = drops
    f = bk = tot = 0                                       # a push that is stopped: who can see why?
    for v in E:
        for i in range(B.n):
            for p in (v[i]-1, v[i]+1):
                if 0 <= p < B.s[i][3]:
                    h = {k for *_, k in B.hits(v[:i]+(p,)+v[i+1:])}
                    if h: tot += 1; f += h == {0}; bk += h == {1}
    out["stopped_pushes"] = dict(total=tot, seen_only_in_front=f, seen_only_behind=bk)
    out["route"] = [l for l, *_ in route]; out["start"] = s0; out["end"] = v
    w = explore(out["route"] and apply(B, s0, out["route"]), B.moves, lambda v: B.clear(v, 1)); out["way_back"] = w["shortest"]
    return out
def apply(B, v, route):
    for i, p in route: v = v[:i]+(p,)+v[i+1:]
    return v
if __name__ == "__main__":
    for k in ([int(sys.argv[1])] if len(sys.argv) > 1 else range(len(BOARDS))):
        print("board", k); [print("  ", a, b) for a, b in report(BOARDS[k]).items()]
