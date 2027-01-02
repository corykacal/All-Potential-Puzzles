"""Draws the wall at true sizes (mm) and tests the contacts. Run: python3 sketch_it.py [draft] [board number]"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")), HERE]
from sketch import *
import solve
U, T, G, B_ = 14, 12, .35, 7           # cell, wall thickness, gap per side, blade thickness
W, H = 11, 8
CO = ["yellow", "blue", "green", "purple", "orange"]
cx = lambda x: (x-5)*U
cy = lambda y: (y+.5)*U+18             # height of a cell's middle above the table
def up(m): return m.rotate([90, 0, 0])      # flat drawing -> standing wall, its face towards the viewer (-y)
def region(cells): return unary_union([rect2(cx(x)-U/2, cy(y)-U/2, cx(x)+U/2, cy(y)+U/2).buffer(.01) for x, y in cells])
def soft(shape, r): return shape.buffer(-r).buffer(2*r).buffer(-r)
HEART = affinity.translate(heart2(39), 0, cy(4)+1.2)
def slot2(s):
    o, x, y, k = s[:4]; a, b = (x, y), (x+(0 if o else k), y+(k if o else 0))
    return rect2(cx(a[0])-(4 if o else 6.9), cy(a[1])-(6.9 if o else 4), cx(b[0])+(4 if o else 6.9), cy(b[1])+(6.9 if o else 4)).buffer(G)
def neck2(s, p):
    o, x, y = s[:3]; x, y = (x, y+p) if o else (x+p, y); q = (x, y+1) if o else (x+1, y)
    return rect2(cx(x)-(4 if o else 6.9), cy(y)-(6.9 if o else 4), cx(q[0])+(4 if o else 6.9), cy(q[1])+(6.9 if o else 4)).buffer(-1).buffer(1)
def wall(s):
    w2 = rect2(-87, 4, 87, cy(7)+U/2+5); m = solid2(w2, T, -T/2)
    m -= solid2(HEART.buffer(.5), T+2, -T/2-1)
    for b in s: m -= solid2(slot2(b), T+2, -T/2-1)
    ring = HEART.buffer(3).difference(HEART.buffer(.5))
    parts = [up(m), box(196, 64, 6), box(188, 30, 11)]
    for sx in (-1, 1): parts += [box(16, 30, cy(7)+U/2+9).translate([sx*94, 0, 0]), box(20, 34, 5).translate([sx*94, 0, cy(7)+U/2+9]), ball(8.5).translate([sx*94, 0, cy(7)+U/2+20])]
    top = cy(7)+U/2+5
    for k in range(7): parts.append(box(22.5, 22, 7).translate([(k-3)*24.6, 0, top]))
    parts.append(box(174, 16, 2).translate([0, 0, top-1]))
    return join(parts)
def bolt(s, cs, p):
    """Front blade, neck and rear blade of one bolt at stop p."""
    n2 = neck2(s, p); c = n2.centroid; out = []
    for side, z in ((0, T/2+G), (1, -T/2-G-B_)):
        sh = soft(region(cs[p][side]), 2.5).buffer(-G); out.append(solid2(sh, B_, z))
        out.append(solid2(affinity.translate(disc2(5), c.x, c.y), 5, z+B_-.01 if side == 0 else z-5+.01))
    out.append(solid2(n2, T+2*G+.2, -T/2-G-.1))
    return up(join(out))
def scene(Bd, v, heart="in", look=0, skip=()):
    s = Bd.s; sc = [(wall(s), "silver")]
    for i in range(Bd.n):
        if i not in skip: sc.append((bolt(s[i], Bd.c[i], v[i]), CO[i]))
    h = up(solid2(HEART.buffer(-.1), T, -T/2))
    if heart == "in": sc.append((h, "red"))
    if heart == "out": sc.append((h.translate([0, 0, -cy(4)-1.2+20]).translate([0, -62, 0]), "red"))
    if look: sc = [(m.rotate([0, 0, 180]), c) for m, c in sc]
    return sc
if __name__ == "__main__":
    dr = "draft" in sys.argv; k = ([int(a) for a in sys.argv[1:] if a.isdigit()] or [0])[0]
    b = solve.BOARDS[k]; Bd = solve.Board(b["s"]); s0 = Bd.start(b["start"]); r = explore(s0, Bd.moves, lambda v: Bd.clear(v, 0)); e = solve.apply(Bd, s0, r["route"])
    out = "/tmp/l14/d%d.png" % k if dr else HERE+"/pair.png"
    pair(out, scene(Bd, s0), scene(Bd, e, "out"), tilt=14, yaw=-20, draft=dr)
    if dr: pair("/tmp/l14/b%d.png" % k, scene(Bd, s0, look=1), scene(Bd, e, "out", look=1), tilt=14, yaw=-20, draft=True)
