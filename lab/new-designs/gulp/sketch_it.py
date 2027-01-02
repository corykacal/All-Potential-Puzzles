"""Gulp: true-size parts, pictures and contact tests. Run: python3 -B sketch_it.py [draft]"""
import sys; sys.path.insert(0, __import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit"))); sys.path.insert(0, __import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),".")))
from sketch import *
import solve
P, G = 17.0, .35                     # cell, gap per side
FL = 6.0                             # floor thickness
TOP = FL+2*P                         # top of the treasure space
HY, HZ = 7.0, TOP+9                  # hinge axis
WALL = 6.0
MAROON, GOLD = "#7c3a45", "#e9a820"
COL = dict(crown="yellow", trophy="orange", key="sky", bars=GOLD, lamp="purple", crystal="green")
# world: x = (cell x - 2) * P, y = -(cell y + .5) * P, z = FL + cell z * P
def place(solid, M, shift):
    """Solid is built on cell centres (0, P, 2P...). Turn it by M, shift by cells, then map to the chest."""
    A = np.c_[M.astype(float), np.zeros(3)]
    return solid.transform(A).translate([P*float(s) for s in shift]).translate([-2*P, P/2, P/2]).mirror([0, 1, 0]).translate([0, 0, FL])
S = P-2*G                            # size of one cell of treasure
def slab(x, y, z, r=3): return solid2(rounded(x, y, r), z, -z/2)
def bar(l):                          # an ingot along x, centred
    h = S/2
    return Manifold.batch_hull([box(l, S, 1.5).translate([0, 0, -h]), box(l-7, S-7, 1).translate([0, 0, h-1])])
def crown():
    o = S+P; z0 = -S/2
    body = solid2(rounded(o, o, 6), S, z0)-solid2(rounded(o-6.4, o-6.4, 3.4), S, z0+2.4)
    cuts = []
    for a in range(4):
        for t in (-8.3, 8.3):
            v = solid2(Polygon([(-5.4, 9), (5.4, 9), (0, -2.2)]), 12).rotate([90, 0, 0]).translate([t, -o/2+7, 0]).rotate([0, 0, 90*a]); cuts.append(v)
    body = body-join(cuts)+rod(4, 7, 48, 2.5).translate([0, 0, z0+2])
    gems = join([ball(2.6, 32).translate([t, -o/2+1.1, z0+4.6]).rotate([0, 0, 90*a]) for a in range(4) for t in (-10, 0, 10)])^solid2(rounded(o, o, 6), S, z0)
    return [(body-gems, "yellow"), (gems, "red")], (P/2, P/2, 0)
def trophy():
    r = S/2
    cup = revolve2([(0, -6), (3.6, -6.4), (6.6, -3), (r-1.2, 2), (r-1, 5.6), (r, 6), (r, r), (r-2, r), (r-2.6, 2), (4, -2.6), (0, -2.6)])
    low = revolve2([(0, -r-P), (r, -r-P), (r, -r-P+3.4), (r-2, -r-P+4.6), (4.6, -r-P+7), (3.6, -P+3.4), (5.4, -P+5.4), (3.6, -P+7.4), (3.8, -5), (0, -5)])
    ear = []
    for s in (-1, 1):
        c = affinity.translate(affinity.scale(disc2(1), 10.6, r-1.2), -2.4*s, -.6); ring = c.difference(affinity.translate(affinity.scale(c, .36, .5), -3.4*s, 0))
        ring = ring.intersection(rect2(-P, -r, r, r) if s > 0 else rect2(-r, -r, P, r))
        ear.append(solid2(ring, 7, -3.5).rotate([90, 0, 0]).translate([s*P, 0, 0]))
    return [(cup+low+(join(ear)-rod(r-2, S*2).translate([0, 0, -S])), "orange")], (P, 0, P)
def key():
    r = S/2; T = 13
    bow = unary_union([Point(-r+4.9, 0).buffer(4.9), Point(r-5.5, r-4.7).buffer(4.7), Point(r-5.5, -r+4.7).buffer(4.7), Point(0, 0).buffer(4.5)])
    sh = rect2(0, -3.9, 3*P+r, 3.9).buffer(-.5).buffer(.5); col = rect2(r+1.5, -r+2, r+5, r-2)
    bit = unary_union([rect2(3*P-r, 0, 3*P-1.6, P+r), rect2(3*P+1.6, 0, 3*P+r, P+r-4), rect2(3*P-r, 0, 3*P+r, P+2.5)]).buffer(-.6).buffer(.6)
    return [(solid2(unary_union([bow, sh, col, bit]), T, -T/2)-rod(2.6, 20).translate([-1, 0, T/2-2.5])-rod(2.6, 20).translate([-1, 0, -T/2-17.5]), "sky")], (0, 0, 0)
def bars():
    a = bar(S+P).translate([P/2, 0, 0]); b = bar(S+P).rotate([0, 0, 90]).translate([0, P/2, P])
    weld = box(9, 9, 6).translate([0, 0, S/2-4])
    return [(a+b+weld, GOLD)], (0, 0, 0)
def lamp():
    r = S/2
    body = revolve2([(0, -r), (6.2, -r), (6.4, -r+2), (4.2, -r+4.5), (r-.4, 1.5), (r, 6), (r-.6, 11), (5, 16), (3, 18), (3, 19), (4.1, 21), (2.5, P+r), (0, P+r)])
    sp = sweep_tube([(3, 0, 7), (9, 0, 10), (13, 0, 15), (P+2, 0, P+2), (P+4, 0, P+r-3.2)], 3.6, 24)+revolve2([(0, 0), (4, 0), (4.1, 4.2), (0, 4.2)]).translate([P+r-4.1, 0, P+r-4.2])
    sp = sp+ball(6.4).translate([P-3, 0, P-.5])
    hd = solid2(Point(0, 0).buffer(r, 48).difference(affinity.scale(Point(3.1, 0).buffer(1, 48), 3, 4.6)), 9, -4.5).rotate([90, 0, 0]).translate([-P, 0, 0])
    arm = box(8, 9, 6).translate([-r-1, 0, -4])
    lim = box(3*P, S, 2*P).translate([0, 0, -r])
    return [((body+sp+hd+arm)^lim, "purple")], (P, 0, 0)
def crystal():
    r = S/2/math.cos(math.pi/8)
    return [(revolve2([(0, -S/2), (3.6, -S/2), (r, -S/2+6), (r, P+S/2-7), (3.2, P+S/2), (0, P+S/2)], 8).rotate([0, 0, 22.5]), "green")], (0, 0, 0)
RAW = dict(crown=crown(), trophy=trophy(), key=key(), bars=bars(), lamp=lamp(), crystal=crystal())
TREASURE = {n: [(s.translate(list(o)), c) for s, c in parts] for n, (parts, o) in RAW.items()}
def seated(name, M, shift): return [(place(s, M, shift), c) for s, c in TREASURE[name]]
def loose(name, pos, yaw=0, M=None):
    """Lying on the table, resting at z = 0."""
    M = np.eye(3) if M is None else np.array(M, float); A = np.c_[M, np.zeros(3)]
    ps = [(s.transform(A).mirror([0, 1, 0]).rotate([0, 0, yaw]), c) for s, c in TREASURE[name]]
    bb = [s.bounding_box() for s, _ in ps]; z = min(b[2] for b in bb); cx = (min(b[0] for b in bb)+max(b[3] for b in bb))/2; cy = (min(b[1] for b in bb)+max(b[4] for b in bb))/2
    return [(s.translate([pos[0]-cx, pos[1]-cy, -z]), c) for s, c in ps]
def along(shape, a, b): return solid2(shape, b-a).rotate([90, 0, 90]).translate([a, 0, 0])
# ---------- chest ----------
IX, IY = 5*P+.8, 3*P+.8              # inside
X0 = IX/2+WALL; YB, YF = .4+WALL, -IY+.4-WALL       # outside faces
def chest():
    out = solid2(affinity.translate(rounded(2*X0, YB-YF, 5), 0, (YB+YF)/2), TOP)
    out = out-box(IX, IY, 50).translate([0, .4-IY/2, FL])
    xs = np.linspace(-40, 40, 81); lip = [(x, FL if abs(x) < 9 else FL+21*((abs(x)-9)/31)**1.9) for x in xs]
    mouth = Polygon([(-40, TOP+5)]+lip+[(40, TOP+5)])
    m = solid2(mouth, WALL+1).rotate([90, 0, 0]).translate([0, YF+WALL+.5, 0]); out = out-m
    groove = solid2(Polygon([(-4.5, FL+.01), (4.5, FL+.01), (6, FL-3.2), (-6, FL-3.2)]), IY+WALL-P*.3).rotate([90, 0, 0]).translate([0, .1-.3*P, 0]); out = out-groove
    teeth = []
    for x in (-33.5, -24.5, -15.5, 15.5, 24.5, 33.5):
        z = FL+21*((abs(x)-9)/31)**1.9
        teeth.append(Manifold.batch_hull([box(8.5, 4.6, 1).translate([0, 0, -2.5]), box(1.4, 1.6, .5).translate([0, 0, 9.5])]).translate([x, YF+WALL/2, z]))
    bands = [solid2(affinity.translate(rounded(2*X0+2, YB-YF+2, 6), 0, (YB+YF)/2).difference(affinity.translate(rounded(2*X0-2, YB-YF-2, 4), 0, (YB+YF)/2)), 5, 0)]
    lug = unary_union([Point(HY+1, HZ).buffer(4.5, 32), Polygon([(YB-2, TOP-10), (YB-2, TOP), (HY-3.5, HZ), (HY+5.5, HZ), (YB+1, TOP-10)])])
    hinge = [along(lug, x-5, x+5) for x in (-36, 36)]
    out = out+join(hinge)
    return [(out, "navy"), (join(teeth), "white"), (join(bands)-box(20, 40, 20).translate([0, YF, FL-5.6]), "grey")]
def tongue(out=0.0):
    """out = 0 is in, out = 1 is two cells out."""
    yi = -P-G; yo = YF-19
    side = Polygon([(yi, FL+.3), (yi, FL+13), (YF+2, FL+12.5), (YF-6, FL+11.5), (YF-13, FL+8), (yo, FL-1), (yo, 1), (yo+5, .6), (YF-4, FL-1), (YF-.5, FL+.3)]).buffer(-1).buffer(1)
    plan = unary_union([rect2(-7.9, yo+8, 7.9, yi), Point(0, yo+8).buffer(7.9, 48)])
    t = solid2(plan, 40)^solid2(side, 40, -20).rotate([90, 0, 90])
    t = t-sweep_tube([(0, yi-9, FL+13.6), (0, YF, FL+12.6), (0, YF-8, FL+11.2), (0, YF-13, FL+8.4)], 1.3, 16)
    keel = solid2(Polygon([(-4.1, FL+.5), (4.1, FL+.5), (5.6, FL-2.8), (-5.6, FL-2.8)]), -YF-P).rotate([90, 0, 0]).translate([0, -P, 0])
    tail = solid2(Polygon([(-4.1, FL-.2), (4.1, FL-.2), (5.5, FL-2.8), (-5.5, FL-2.8)]), P*.6).rotate([90, 0, 0]).translate([0, -P*.4, 0])
    return [((t+keel+tail).translate([0, -2*P*out, 0]), "red")]
def turned(m, deg): return m.translate([0, -HY, -HZ]).rotate([-deg, 0, 0]).translate([0, HY, HZ])
def socket(x, y): return ((x-2)*P, -(y+.5)*P)
LONG, SHORT = 27.5, 11.0
def fang_solid(f, curved=False):
    l = LONG if f[0] == "L" else SHORT; x, y = socket(int(f[1]), int(f[2])); r = 5.0 if f[0] == "L" else 4.2
    if curved:                        # the same fang bent round the hinge, only for the count "what if"
        d = HY-y; rr = math.hypot(d, HZ-TOP-.5); th = l/rr
        return sweep_tube([(x, HY-rr*math.cos(t), HZ-rr*math.sin(t)) for t in np.linspace(0, th, 8)], 3)
    return Manifold.batch_hull([rod(r, 1, 48).translate([0, 0, -1]), ball(1.2, 24).translate([0, 0, -l+1.2])]).translate([x, y, TOP+.5])
def jaw(fangs, deg, split=False):
    yc = (YB+YF)/2; R = (YB-YF)/2; zl = TOP+.5
    prof = affinity.translate(affinity.scale(Point(0, 0).buffer(1, 64), R, 27), yc, zl+3).intersection(rect2(YF, zl+2.2, YB, 120)).union(rect2(YF, zl, YB, zl+4))
    lid = lid_all = along(prof, -X0, X0)
    bd = prof.buffer(1).intersection(rect2(-200, zl, 200, 200)); bands = join([along(bd, a, b) for a, b in ((-X0-1, -X0+5), (X0-5, X0+1))])
    pal = box(IX-1, IY-1, 1.2).translate([0, .4-IY/2, zl-.01])
    holes = join([rod(2.6, 8, 32).translate([*socket(x, y), zl-4]) for x in range(5) for y in range(3) if not any(f[1:] == "%d%d" % (x, y) for f in fangs)])
    lid = lid-join([box(11.5, 12, 40).translate([x, HY+.2, zl-1]) for x in (-36, 36)])
    lid = lid+join([along(Point(HY+1, HZ).buffer(4.5, 32).union(rect2(HY-4, zl+1, HY+1, HZ+4.5)), a, b) for a, b in ((-29.5, 29.5),)])
    lid = lid-pal; pal = pal-holes
    lid = lid-holes
    teeth = []
    for x, h in ((-35.6, 7), (-28, 9.5), (-20, 12), (-12, 14), (12, 14), (20, 12), (28, 9.5), (35.6, 7), (-4, 10), (4, 10)):
        w = 8 if abs(x) > 5 else 7
        teeth.append(Manifold.batch_hull([box(w, 4.6, 1).translate([0, 0, -.6]), box(1.2, 1.6, .5).translate([0, 0, -h])]).translate([x, YF+WALL/2, zl+.5]))
    eyes, slit, brow = [], [], []
    for s in (-1, 1):
        c = np.array([s*20, YF+11, zl+21.5]); e = ball(10.5, 96).translate(list(c)); eyes.append(e)
        sl = ball(10.9, 96).translate(list(c))^solid2(affinity.scale(disc2(1), 2.9, 8.6), 40).rotate([90, 0, 0]).rotate([-22, 0, 0]).translate(list(c))
        slit.append(sl)
        b = ball(12.6, 96)-ball(10.9, 96)-box(40, 40, 40).translate([0, 0, -40]).rotate([-22, 0, 0]).rotate([0, s*13, 0])
        brow.append(b.translate(list(c)))
    cutter = join(eyes)
    parts = [(lid-cutter+(join(brow)-box(300, 300, 100).translate([0, 0, zl-100])), "navy"), (bands-lid_all, "grey"), (pal, MAROON), (join([fang_solid(f) for f in fangs]+teeth), "white"), (join(eyes)-join(slit), "yellow"), (join(slit), "black")]
    return [(turned(m, deg), c) for m, c in parts]
FANGS = ("L11", "s21", "s42")
BAD = 1388                          # a packing that fits round the fangs of the shut jaw but not past them
def solution(fangs=FANGS, n=0):
    b = solve.Box(); i = int(np.flatnonzero(b.fits(fangs))[n]); return b, i
def filled(b, i): return [p for n, (m, h, M, t) in b.sit(i).items() for p in seated(n, M, t)]
def solids(ps): return [m for m, _ in ps]
def jaw_hits(load, fangs, steps=104):
    """Close the jaw from 104 degrees to 0. Returns the angle where a fang first meets treasure, or None."""
    f = join([fang_solid(k) for k in fangs]); return next((a for a in range(steps, -1, -1) if any(clash(turned(f, a), m) > 1 for m in load)), None)
def cut(ps, x, keep=1):
    k = box(400, 400, 400).translate([x+keep*200, 0, -100]); return [(m ^ k, c) for m, c in ps if not (m ^ k).is_empty()]
def checks(b, i):
    load = solids(filled(b, i)); names = [n for n in b.sit(i) for _ in TREASURE[n]]; walls = join(solids(chest()))
    print("treasure against treasure, worst overlap mm3: %.2f" % max(clash(p, q) for (n, p), (m, q) in itertools.combinations(list(zip(names, load)), 2) if n != m))
    print("treasure against chest and tongue: %.2f" % max(clash(p, q) for p in load for q in (walls, tongue()[0][0])))
    print("tongue slides in under the packed treasure, first hit:", sweep(tongue(1)[0][0], load+[walls], lambda m, t: m.translate([0, 2*P*t, 0])))
    print("jaw on the answer, first hit at angle:", jaw_hits(load, FANGS))
    j = join(solids(jaw(FANGS, 0))); print("shut jaw against treasure, chest, tongue: %.2f" % max(clash(j, q) for q in load+[walls, tongue()[0][0]]))
    print("whole jaw closing on chest, largest overlap at any angle: %.2f" % max(clash(turned(j, a), walls) for a in range(0, 105, 4)))
    order = solve.loadable(b.masks(i)); done = []
    for n in order:
        me = [m for m, k in zip(load, names) if k == n]; r = sweep(join(me), done+[walls], lambda m, t: m.translate([0, 0, 70*(1-t)])); print("  lower in", n, "first hit:", r); done += me
    paper, real = b.fits(FANGS, False), b.fits(FANGS, True); rnd = random.Random(3)
    for k in rnd.sample(list(np.flatnonzero(paper & ~real)), 12): print("  false fit", k, "fang stops at", jaw_hits(solids(filled(b, k)), FANGS), "degrees; overlap when shut %.1f" % max(clash(join([fang_solid(f) for f in FANGS]), m) for m in solids(filled(b, k))))
import itertools, random
if __name__ == "__main__":
    draft = "draft" in sys.argv
    b, i = solution(); sit = b.sit(i)
    if "check" in sys.argv: checks(b, i); sys.exit()
    full = [p for n, (m, h, M, t) in sit.items() for p in seated(n, M, t)]
    flat = np.eye(3)
    hoard = loose("crown", (-84, -44), 24)+loose("trophy", (-56, -98), 14)+loose("key", (46, -134), -14)+loose("bars", (66, -86), 35)+loose("lamp", (100, -40), -14)+loose("crystal", (-36, -142), 40, [[0, 0, -1], [0, 1, 0], [1, 0, 0]])
    start = chest()+tongue(1)+jaw(FANGS, 104)+hoard
    win = chest()+tongue(0)+jaw(FANGS, 0)+full
    pair("pair.png", start, win, draft=draft, tilt=27, yaw=-22)
    bad = filled(b, BAD); stop = jaw_hits(solids(bad), FANGS)+1
    half = [p for n in ("key", "bars", "crystal", "lamp") for p in seated(n, *sit[n][2:])]+loose("crown", (-78, -60), 20)+loose("trophy", (-30, -112), 14)
    x = -P                            # cut through the long fang
    film("how.png", [chest()+tongue(1)+jaw(FANGS, 104)+half, cut(chest()+tongue(0)+jaw(FANGS, stop)+bad, x), cut(chest()+tongue(0)+jaw(FANGS, 30)+full, x), cut(chest()+tongue(0)+jaw(FANGS, 0)+full, x)], draft=draft, tilt=24, yaw=-52, columns=2, zoom=1.0)
