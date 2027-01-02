#!/usr/bin/env python3
"""Will friction make a move of the Gemfall lantern stick?

python3 friction.py              table for the sizes in ../cad/dims.js, ends with PASS or FAIL against friction 0.5
python3 friction.py --proposed   the same with the sizes of PROPOSED below
python3 friction.py --quick      formulas only, without the contact model

Lengths in mm, forces in N, angles in degrees. `g` is how far every printed face stands proud of the drawing (negative: thin).
Formulas are in the rows; the contact model is a rigid part in its guides with Coulomb friction. It tries every way the part can
lean in its play. A lean "locks" when contact forces can balance the push whatever its size. Nothing here has been printed."""
import json, math, os, subprocess, sys
import numpy as np
from scipy.optimize import nnls
from scipy.spatial import HalfspaceIntersection

HERE = os.path.dirname(os.path.abspath(__file__))
D = json.loads(subprocess.check_output(["node", "-e", "console.log(JSON.stringify(require(process.argv[1])))", os.path.join(HERE, "../cad/dims.js")]))
PROPOSED = dict(endFit=0.45, hexFit=0.35, doorFit=0.35, ringFit=0.4, snapFit=0.4, barb=1.4, toothTip=27.1, rimR=31.2, gapR=25.9, padW=14.0,
                back=0.15, front=0.5, padPocket=2.0)      # these three are not in dims.js yet, see README.md
NEW = "--proposed" in sys.argv
D.update(back=0.3, front=0.35, padPocket=0)              # play behind and in front of a bar, written inside housing.js
if NEW: D.update(PROPOSED)
BACK, FRONT = D["back"], D["front"]
FINGER = 10.0                   # N, a firm sideways push of a finger on a floor
LIMIT, MUS = 0.5, (0.2, 0.35, 0.5)
E = 3000.0                      # PLA, MPa
SKIN = 0.45                     # dry finger on a flat surface: median of a review, range 0.2 to 1
THIN, FAT = -0.2, 0.15          # print spread used in the CAD notes; guides/print_fit.md allows 0.1 to 0.2 a face
deg, rad, atan = math.degrees, math.radians, math.atan

# ---------------------------------------------------------------- contact model
FACETS, SCALE = 12, 30.0        # the friction cone is replaced by a slightly larger 12-sided pyramid (3.5% on the safe side)
def cone(n, mu):
    n = np.asarray(n, float); a = np.array([1., 0, 0]) if abs(n[0]) < .8 else np.array([0, 1., 0])
    s = np.cross(n, a); s /= np.linalg.norm(s); t = np.cross(n, s); w = 2 * np.pi * np.arange(FACETS) / FACETS
    return n + mu / math.cos(math.pi / FACETS) * (np.outer(np.cos(w), s) + np.outer(np.sin(w), t))
def holds(P, N, mu, p, F):
    G = np.vstack([np.hstack([c := cone(n, mu), np.cross(q, c) / SCALE]) for q, n in zip(P, N)]).T
    b = -np.r_[F, np.cross(p, F) / SCALE]
    return nnls(G, b, maxiter=2000)[1] < 1e-7
def leans(C, dof):
    """C = [(point, wall normal into the part, gap, name)]. Every extreme lean, as the sets of contacts that touch at once."""
    P = np.array([c[0] for c in C], float); N = np.array([c[1] for c in C], float); gap = np.array([c[2] for c in C], float)
    J = np.hstack([N, np.cross(P, N) / SCALE])[:, dof]
    V = HalfspaceIntersection(np.hstack([-J, -gap[:, None]]), np.zeros(len(dof)), qhull_options="QJ").intersections
    S = {tuple(np.flatnonzero(gap + J @ v < 2e-3)) for v in V if np.isfinite(v).all() and (gap + J @ v).min() > -1e-3}
    return P, N, [s for s in S if not any(set(s) < set(t) for t in S)]
def lock(P, N, sets, pushes, hi=3.0, tol=0.01):
    best, why = hi, None
    for lab, p, F in pushes:
        p, F = np.array(p, float), np.array(F, float) / np.linalg.norm(F)
        for s in sets:
            i = list(s)
            if not holds(P[i], N[i], best - tol, p, F): continue
            lo, h = 0.0, best - tol
            while h - lo > tol:
                m = (lo + h) / 2; lo, h = (lo, m) if holds(P[i], N[i], m, p, F) else (m, h)
            best, why = h, (lab, s)
    return best, why

def bar_contacts(b, g=0.0):
    """bar at bearing 0: x outward, y sideways, z up; free to slide along z"""
    zb = D["step"] * b; e, bk, fr = D["endFit"] - 2 * g, BACK - 2 * g, FRONT - 2 * g
    fw, tw, x0, x1, T, R0 = D["footW"] / 2, D["toothW"] / 2, D["barIn"], D["barOut"], D["roofTop"], D["roofZ"]
    z0 = D["footLow"] + zb; z1 = min(z0 + D["footH"], -.3); C = []
    for s in (1, -1):
        for x in (x0, x1 - D["frontBevel"]):
            C += [((x, s * fw, z), (0, -s, 0), e, "foot side") for z in (z0, z1)]
            C += [((x, s * tw, R0 + .5), (0, -s, 0), e, "roof side"), ((x, s * tw, min(T, T - (x - D["roofFlat"]))), (0, -s, 0), e, "roof side")]
        C += [((x0, s * (fw - .5), z0), (1, 0, 0), bk, "niche back"), ((x0, s * (fw - .5 if b == 2 else D["spineW"] / 2), 0), (1, 0, 0), bk, "niche back")]
        C += [((x0, s * tw, z), (1, 0, 0), bk, "roof back") for z in (T - 1.7, T)]      # below that the slot is cut deeper for the top tooth
        C += [((x1, s * (tw - 1), z), (-1, 0, 0), fr, "roof front") for z in (R0, R0 + 9.7)]
        C += [((x1, s * 2.5, D["bumpZ"]), (-1, 0, 0), .6, "ring")]
    return C
def bar_pushes(place, b, err):
    zb = D["step"] * b; y = D["toothW"] / 2; c, s = math.cos(rad(err)), math.sin(rad(err)); out = []
    if place == "pad edge": pts, ways = [(D["barOut"], q * D["padW"] / 2, z + zb) for q in (-1, 1) for z in (D["padTop"] - D["padH"], D["padTop"])], (1, -1)
    if place == "pad middle": pts, ways = [(D["barOut"], 0, z + zb) for z in (D["padTop"] - D["padH"], D["padTop"])], (1, -1)
    if place == "top": pts, ways = [(x, q, D["headTop"] + zb) for x in (D["barIn"], D["barOut"]) for q in (-y, 0, y)], (-1,)
    if place == "tooth": pts, ways = [(D["toothTip"] + .8, q, z + zb) for q in (-y, y) for z in (D["discMid"] - 2 * D["step"], 3 * D["pitch"] + D["discMid"])], (1, -1)
    for p in pts:
        for w in ways:
            for a in ((90, 135, 180, 225, 270) if err else (0,)):   # sideways and inward; a fingertip cannot pull outward
                out.append((f"{place}, {'up' if w > 0 else 'down'}", p, (s * math.cos(rad(a)), s * math.sin(rad(a)), w * c)))
    return out

def soft_side(): return E * D["leafB"] * D["leafT"] ** 3 / (4 * (-D["leafRoot"] - D["hexAF"] / 12 ** .5) ** 3)  # N/mm across the springs, the axle's near edge on one leaf
def rim_room(g=0.0):
    """air left between rim and bar when a finger pushes the floor over and the bar leans in"""
    return D["barIn"] - D["rimR"] - 2 * g - max(0, BACK - 2 * g) - max(D["bore"] - D["hexCut"] - 2 * g, max(0, D["leafGap"] - 2 * g) + FINGER / soft_side())
def floor_contacts(turned, g=0.0):
    """one floor: x towards its marble hole, free to turn about z. Bars stand 30 deg off the hole; `turned` is its angle to them"""
    C = []; c = D["bore"] - D["hexCut"] - 2 * g; H = D["pitch"]
    u = lambda a: np.array([math.cos(rad(a)), math.sin(rad(a)), 0])
    for z, A in ((.5, (-49, 0, 49, 126, 180, 234)), (9, (-49, 0, 49, 126, 180, 234)), (H - D["discT"], (-45, 0, 45, 138, 180, 222)), (H, (-45, 0, 45, 138, 180, 222))):
        C += [(D["bore"] * u(a) + [0, 0, z], -u(a), c, "bore") for a in A]      # the bore is open where the springs are, and the core stands inside it
    C = [(p, -n, k, m) for p, n, k, m in C]                                      # core pushes the bore wall outward
    C += [(9.8 * u(a), (0, 0, 1), .02, "hub below") for a in range(0, 360, 45)] + [(9.6 * u(a) + [0, 0, H], (0, 0, -1), D["seatPlay"], "hub above") for a in range(0, 360, 45)]
    C += [((0, q * 5.6, z), (0, q, 0), D["leafGap"] + FINGER / soft_side(), "spring") for q in (1, -1) for z in (H - D["leafB"], H)] if rim_room() > 0 else []
    if rim_room() <= 0: C += [(D["rimR"] * u(30 + turned + 120 * k) + [0, 0, D["discMid"]], -u(30 + turned + 120 * k), max(.02, D["barIn"] - D["rimR"] - BACK), "bar back") for k in range(3)]
    return C
def floor_pushes(inward, down):
    """finger at the rim: tangential, turned `inward` degrees towards the axle and pressing down `down` times as hard as it turns"""
    out = []
    for a in range(0, 360, 30):
        r = np.array([math.cos(rad(a)), math.sin(rad(a)), 0]); t = np.array([-r[1], r[0], 0])
        out.append((f"finger at {a}", D["rimR"] * r + [0, 0, D["pitch"]], t - math.tan(rad(inward)) * r - [0, 0, down]))
    return out

# ---------------------------------------------------------------- bending of a bar pressed inward at its pad
def bend(b, zs):
    """inward movement per newton at heights zs: bar on two props, the niche edge z = 0 and the roof edge"""
    L = D["roofTop"] - 1.7; n = 226; h = L / n; t = D["barOut"] - D["barIn"]; zb = D["step"] * b; K = np.zeros((2 * n + 2,) * 2)
    for i in range(n):
        z = (i + .5) * h - zb; w = D["padW"] if D["padTop"] - D["padH"] < z < D["padTop"] else D["toothW"] if z >= D["padTop"] else D["spineW"]
        k = E * w * t ** 3 / 12 / h ** 3 * np.array([[12, 6 * h, -12, 6 * h], [6 * h, 4 * h * h, -6 * h, 2 * h * h], [-12, -6 * h, 12, -6 * h], [6 * h, 2 * h * h, -6 * h, 4 * h * h]])
        K[2 * i:2 * i + 4, 2 * i:2 * i + 4] += k
    f = np.zeros(2 * n + 2); f[2 * round((D["padTop"] - D["padH"] / 2 + zb) / h)] = 1; free = [i for i in range(2 * n + 2) if i not in (0, 2 * n)]
    x = np.zeros(2 * n + 2); x[free] = np.linalg.solve(K[np.ix_(free, free)], f[free]); return [float(x[2 * round(z / h)]) for z in zs]

# ---------------------------------------------------------------- springs, with friction and play
def tongue(g):
    """click ring tongue: radial force once the bar has used up its play behind it"""
    d = max(0, D["bump"] + 2 * g - (BACK - 2 * g)); return E * (D["ringH"] + 2 * g) * (D["tongueT"] + 2 * g) ** 3 * d / (4 * D["tongueL"] ** 3)
def bar_click(g, mu):                       # ridge flank at 45 deg, and the same force rubs on the wall behind the bar
    return tongue(g) * (math.tan(rad(45) + atan(mu)) + mu)
def floor_click(g, mu):
    """largest finger force at the rim over one click"""
    R, flat, half, best = D["hexCut"] + g, D["hexAF"] / 2 + g, D["hexAF"] / 2 + D["leafGap"] - g, 0; psi = math.acos(flat / R)
    for q in range(200):
        M = 0
        for s in (1, -1):
            th = psi * (1 - q / 200); d = R * math.cos(th) - half
            if d > 0: M += E * (D["leafB"] + 2 * g) * (D["leafT"] + 2 * g) ** 3 * d / (4 * (s * R * math.sin(th) - D["leafRoot"]) ** 3) * R * (math.sin(th) + mu * math.cos(th))
        best = max(best, M)
    return best / D["rimR"]
def solve(f):                               # where a falling function of friction crosses zero
    lo, hi = 0.0, 3.0
    if f(lo) <= 0: return 0.0
    while hi - lo > 1e-4: m = (lo + hi) / 2; lo, hi = (m, hi) if f(m) > 0 else (lo, m)
    return lo
def pinch(mu):
    """degrees of turn, just before the fall, in which turning back locks: marble between the hole's edge and the cheek"""
    R, c = D["gemR"], D["cheekEnd"]; w1 = math.sqrt(4 * R * R - c * c); b = atan(mu); y = 90 - 2 * deg(b)
    w0 = R + R * math.sin(rad(y)) if R * math.cos(rad(y)) >= c else math.sqrt(max(0, (2 * R * math.cos(b)) ** 2 - c * c))
    return deg((w1 - w0) / D["pocketR"])
def press_fit(gap, area, r):                # solid shaft in a wide block, taken down by 0.2 for thin walls and infill: order of magnitude only
    return 0.2 * LIMIT * E * max(0, -gap) / (2 * r) * area

def main():
    rows = []; num = lambda m, x=3.0: f">{x:g}" if m >= x - .02 else f"{m:.2f}"
    def add(kind, move, worst, mu, force, note=""): rows.append((kind, move, worst, mu, force, note)); m = num(mu); print(f"{kind:5s} {'ok  ' if mu >= LIMIT else 'FAIL' if kind in ('jam', 'known') else 'weak'} {move:36s} {worst:58s} {m:>6s} {mu / LIMIT:6.1f}x  {force}", flush=True)
    print(("PROPOSED sizes: " + ", ".join(f"{k} {v}" for k, v in PROPOSED.items()) if NEW else "Sizes as in dims.js") + f"\n{'':10s} {'move':36s} {'worst case':58s} {'locks':>6s} {'margin':>7s}  force")
    # gaps in a fat print: a gap is used up from both sides
    for n, gap, where in (("slide a bar", D["endFit"], "foot in niche, head in roof"), ("push the core in", D["hexFit"], "hexagon in socket and roof"), ("drop the door in", D["doorFit"], "door in its slot"), ("put the click ring on", D["ringFit"], "ring on base"), ("core arms through the throat", D["snapFit"], "arms in throat")):
        left = gap - 2 * FAT; area, r = {"push the core in": (38 * 25.6, 5.5), "slide a bar": (2 * 5 * 25, 6)}.get(n, (0, 1)); f = press_fit(left, area, r)
        add("jam", n, f"{where}, faces {FAT} fat: {left:+.2f} a side left", 9 if left > .03 else 0.0, f"order of {f:.0f} N to force it" if f > 1 else "no room left" if left <= .03 else "free")
    if "--quick" not in sys.argv:
        res = {}
        for b in range(3):
            P, N, S = leans(bar_contacts(b), [0, 1, 3, 4, 5])
            for place in ("pad middle", "pad edge", "top", "tooth"):
                for err in (0, 30, 45): m, why = lock(P, N, S, bar_pushes(place, b, err)); res[place, err] = min(res.get((place, err), (9,)), (m, b, why and why[0]))
        for place in ("pad middle", "pad edge", "top", "tooth"):
            for err in (0, 30, 45): m, b, why = res[place, err]; add("jam" if err < 45 else "feel", f"push a bar at the {place}", f"{err} deg off line, bar at stop {b} (contact model)", m, "none at any force" if m > LIMIT else "")
        for inward, down, lab in ((30, 0, "push 30 deg inward"), (45, 0, "push 45 deg inward"), (deg(atan(1 / SKIN)), 0, f"dragged by skin {SKIN}, pressed inward"), (30, 1, "30 deg inward, pressed down as hard"), (0, 1 / SKIN, f"dragged by skin {SKIN}, pressed down")):
            best = 9
            for turned in (0, 60):
                P, N, S = leans(floor_contacts(turned), [0, 1, 2, 3, 4]); best = min(best, lock(P, N, S, floor_pushes(inward, down))[0])
            add("jam" if inward <= 45 and down <= 1 else "feel", "turn a floor", lab + (", rim clear of the bars" if rim_room() > 0 else ", rim on two bars"), best, "none at any force" if best > LIMIT else "")
    # thumb
    mid = [i * D["pitch"] + D["discMid"] for i in range(4)]; c = max(max(bend(b, mid)) for b in range(3)); tip = D["toothTip"] - D["gapR"]
    if D["padPocket"]: add("jam", "slide a bar with a thumb", "thumb pushes the edge of a pocket in the pad", 9, "")
    else:
        add("jam", "slide a bar with a flat thumb", f"skin {SKIN} drives, guides brake with the same press", SKIN, "press needed, as drawn: " + ", ".join(f"{bar_click(0, m) / (SKIN - m):.0f} N at {m}" for m in MUS if m < SKIN))
    touch = lambda g: max(0, (tip - 2 * g - max(0, BACK - 2 * g)) / c)
    print(f"      thumb press that bends a bar until a tooth tip meets a floor edge: {touch(0):.1f} N as drawn, {touch(THIN):.1f} N thin, {touch(FAT):.1f} N fat ({c:.3f} mm per N); its 0.7 bevel is used up {0.7 / c:.0f} N later")
    print(f"      air between rim and bar with a {FINGER:.0f} N sideways finger and the bar leaning in: {rim_room(THIN):+.2f} thin, {rim_room():+.2f} as drawn, {rim_room(FAT):+.2f} fat; across its springs a floor gives 1 mm per {soft_side():.0f} N")
    # clicks
    add("feel", "bar drawn home by its click", "45 deg flank, wall behind: needs tan(45 - f) > mu", solve(lambda m: math.tan(rad(45) - atan(m)) - m), "")
    for g, n in ((THIN, "thin"), (0, "as drawn"), (FAT, "fat")): print(f"      click forces {n:9s}" + "; ".join(f"friction {m}: bar {bar_click(g, m):4.1f} N, floor {floor_click(g, m):3.1f} N at the rim" for m in MUS))
    add("feel", "floor springs home from a tooth", "15 deg off: needs tan 15 > mu", math.tan(rad(15)), "")
    print("      floor returns by itself from within " + ", ".join(f"{max(0, 30 - deg(atan(m))):.0f} deg at friction {m}" for m in MUS))
    # stack
    r1, r2 = 8.27, 8.05                     # friction radii of hub on hub and roof on hub, measured on the STLs
    print(f"      hand on the roof: each newton adds " + ", ".join(f"{m * (r1 + r1) / D['rimR']:.2f} N at {m}" for m in MUS) + " at the rim; own weight of the stack adds under 0.6 N")
    for g, n in ((THIN, "thin"), (0, "as drawn"), (FAT, "fat")): T = floor_click(g, .2) * D["rimR"]; print(f"      floor carried past its click if hub faces differ by 0.1 in friction: roof press {T / (.1 * r1):.0f} N, {n}")
    add("jam", "turn a floor back off a tooth", "flush side faces: bore lever against tooth lever", 29 / D["bore"], "bar springs the floor back")
    # mixed
    arm = 2 * (29 - 9.8) / D["pitch"] * D["bore"] + 9.8                 # friction lever of a push down on the rim: two bore contacts and the hub edge
    print(f"      a floor up to 15 deg off its click, or a bar up to {D['step'] - D['toothH']:.2f} mm off, touches nothing. Beyond that flat meets flat: a hard stop, no wedge")
    for a in (45, 60): add("info", f"if {a} deg lead-ins were added", "bar nudges floor home", solve(lambda m: math.tan(rad(a) - atan(m)) * (29 - m * D["bore"]) - m * arm), ""); add("info", "", "floor nudges bar home", solve(lambda m: math.tan(rad(90 - a) - atan(m)) - m), "")
    # marble
    add("jam", "cheek pushes marble over flat floor", "wall at right angles to floor: tan 45", 1.0, "weight of the marble only, 0.05 N")
    add("known", "turn back with the marble half down", "hole edge and cheek face each other", 0.0, "locks for the last " + ", ".join(f"{pinch(m):.1f} deg at {m}" for m in MUS) + " before the fall; turning on frees it")
    # assembly
    N2 = lambda g: 2 * E * (D["hexAF"] + 2 * g) * (D["armT"] + 2 * g) ** 3 * (D["barb"] - D["snapFit"] + 2 * g) / (4 * D["throat"] ** 3); NL = lambda g: 3 * E * (D["ringH"] + 2 * g) * (D["latchT"] + 2 * g) ** 3 * (D["latchBite"] + 2 * g) / (4 * D["latchL"] ** 3)
    add("jam", "snap the core in", "24 deg ramp on the arms: tan(66)", math.tan(rad(66)), f"{N2(0) * math.tan(rad(24) + atan(.5)):.0f} N, fat {N2(FAT) * math.tan(rad(24) + atan(.5)):.0f} N, plus 8 floor springs")
    add("jam", "snap the click ring on", "33 deg ramp on the hooks: tan(57)", math.tan(rad(57)), f"{NL(0) * math.tan(rad(33) + atan(.5)):.0f} N, fat {NL(FAT) * math.tan(rad(33) + atan(.5)):.0f} N, all three at once")
    add("info", "lift a floor on the core by its rim", "drawer: hub length / (2 x rim radius)", D["pitch"] / (2 * D["rimR"]), "only when parts are tried out loose: push at the hub")
    bad = [r for r in rows if r[0] == "jam" and r[3] < LIMIT]; weak = [r for r in rows if r[0] == "feel" and r[3] < LIMIT]
    print(f"\n{'FAIL' if bad else 'PASS'} at friction {LIMIT}: {len(bad)} of {sum(r[0] == 'jam' for r in rows)} jam rows lock; {len(weak)} of {sum(r[0] == 'feel' for r in rows)} feel rows are weak; the marble row is known and no shape cures it")
    for r in bad: print("  ", r[1] + ":", r[2], "|", r[4])
    return bool(bad)
sys.exit(main())
