"""The puzzle map of flat parts that slide and turn all the way round.

    python3 flat_turns.py examples/flat_rod_corner.json          answer one question
    python3 flat_turns.py examples/flat_rod_corner.json --map    the whole map

Statement, proof and limits: research/universal/flat_turns_map.md. The search itself is flat_turns.cpp.
This file reads models, starts the search, checks every motion with separate arithmetic and brackets
critical sizes. Lengths are in mm, angles in radians.

A model is a dictionary:
  freedoms  list of {"name","kind":"shift","range":[lo,hi]} and {"name","kind":"turn","range":[lo,hi],
            "cyclic":true,"cells":n}. A cyclic turn closes up: both ends are the same position.
  parts     list of {"name","flat":[{"layer":0,"poly":[[x,y],...],"eps":0}],"at":[x,y],"angle0":0,"turn":{freedom:ratio}}.
            "at" holds numbers or names of shifts. "turn" gives turns per unit of each named turn, so meshed
            gears share one freedom. Every poly is convex and counterclockwise. Parts touch only within a layer.
            eps: the real piece lies between poly and poly grown by eps. The outer map uses poly, the
            inner map adds eps, so a round piece is covered by a polygon drawn inside it.
  start     {freedom:value}          goal   {"in":{freedom:[lo,hi]}} with null for no limit
  places    {name:{freedom:[lo,hi] or value}}, looked up in the finished map
"""
import json, math, os, subprocess, sys, hashlib
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))


def program():
    """Compile flat_turns.cpp once for each version of the source."""
    src = os.path.join(HERE, "flat_turns.cpp")
    tag = hashlib.sha256(open(src, "rb").read()).hexdigest()[:12]
    out = os.path.join(os.environ.get("TMPDIR", "/tmp"), "flat_turns_" + tag)
    if not os.path.exists(out):
        subprocess.run(["g++", "-O2", "-std=c++17", "-w", "-o", out + ".part", src], check=True)
        os.replace(out + ".part", out)
    return out


def text(model, **opt):
    fr = model["freedoms"]; ix = {f["name"]: k for k, f in enumerate(fr)}; out = ["dofs %d" % len(fr)]
    num = lambda v: repr(float(v))
    for f in fr:
        kind = "S" if f["kind"] == "shift" else "C" if f.get("cyclic") else "A"
        out.append(" ".join([kind, num(f["range"][0]), num(f["range"][1]), str(f.get("cells", 16 if kind != "S" else 1))]))
    for k, p in enumerate(model["parts"]):
        at = p.get("at", [0, 0]); w = []
        for v in at: w += [str(ix[v]), "0"] if isinstance(v, str) else ["-1", num(v)]
        t = p.get("turn", {})
        out.append(" ".join(["part", p["name"].replace(" ", "_")] + w + [num(p.get("angle0", 0)), str(len(t))] + [x for n, r in t.items() for x in (str(ix[n]), num(r))]))
        for q in p["flat"]:
            out.append(" ".join(["piece", str(k), str(q.get("layer", 0)), num(q.get("eps", 0)), str(len(q["poly"]))] + [num(c) for v in q["poly"] for c in v]))
    if model.get("start"): out.append("start " + " ".join(num(model["start"][f["name"]]) for f in fr))
    def box(name, b):
        w = []
        for f in fr:
            v = b.get(f["name"]); v = [v, v] if isinstance(v, (int, float)) else v or [None, None]
            w += [num(-1e300 if v[0] is None else v[0]), num(1e300 if v[1] is None else v[1])]
        out.append("goal " + name.replace(" ", "_") + " " + " ".join(w))
    if opt.get("mode", 0) == 0:
        g = model["goal"]["in"]; [box("goal", b) for b in (g if isinstance(g, list) else [g])]
    else:
        for n, b in model.get("places", {}).items(): box(n, b)
    for k, v in opt.items(): out.append("%s %s" % (k, repr(v)))
    return "\n".join(out) + "\n"


def run(model, **opt):
    """opt: mode 0 one question, 1 whole map; minarc mm of rim per smallest arc; maxsec; maxcells; grow; verbose."""
    r = subprocess.run([program()], input=text(model, **opt), capture_output=True, text=True)
    if r.stderr: sys.stderr.write(r.stderr)
    if r.returncode: raise RuntimeError("flat_turns stopped: " + r.stderr)
    return json.loads(r.stdout)


# ---- Separate check of a motion ----------------------------------------------------------------
# No linear program, no arcs, no code shared with the search. Between two way points every freedom
# changes at constant speed. On a time interval the distance g of a corner from an edge is at least
# the smaller end value of its tangent at the middle minus bound(|g''|) h^2 / 2.
def check_motion(model, path, margin=1e-9, least=1e-7):
    """Returns {"ok", "intervals", "clearance"}. ok means: proved free on every time interval."""
    fr = [f["name"] for f in model["freedoms"]]; ix = {n: k for k, n in enumerate(fr)}; P = model["parts"]; pieces = []
    for k, p in enumerate(P):
        for q in p["flat"]:
            v = np.array(q["poly"], float); e = np.roll(v, -1, 0) - v; n = np.stack([e[:, 1], -e[:, 0]], 1) / np.hypot(*e.T)[:, None]
            c = (v.min(0) + v.max(0)) / 2
            pieces.append(dict(part=k, layer=q.get("layer", 0), eps=q.get("eps", 0), v=v, n=n, h=(n * v).sum(1), c=c, r=np.hypot(*(v - c).T).max()))
    still = [not p.get("turn") and not any(isinstance(a, str) for a in p.get("at", [0, 0])) for p in P]
    pairs = [(a, b) for i, a in enumerate(pieces) for b in pieces[i + 1:] if a["part"] != b["part"] and a["layer"] == b["layer"] and not (still[a["part"]] and still[b["part"]])]
    def pose(x, dx, k):
        p = P[k]; at = p.get("at", [0, 0])
        t = np.array([x[ix[a]] if isinstance(a, str) else a for a in at], float); dt = np.array([dx[ix[a]] if isinstance(a, str) else 0 for a in at], float)
        return t, dt, p.get("angle0", 0) + sum(r * x[ix[n]] for n, r in p.get("turn", {}).items()), sum(r * dx[ix[n]] for n, r in p.get("turn", {}).items())
    rot = lambda a: np.array([[math.cos(a), -math.sin(a)], [math.sin(a), math.cos(a)]])
    J = np.array([[0., -1.], [1., 0.]])
    count = 0; clear = math.inf
    def apart(A, B, po, h):
        """Largest proved distance on |s|<=h between pieces A and B, by any one edge of either."""
        ta, da, aa, wa = po[A["part"]]; tb, db, ab, wb = po[B["part"]]
        ca = ta + rot(aa) @ A["c"]; cb = tb + rot(ab) @ B["c"]
        move = (np.hypot(*(da - db)) + abs(wa) * np.hypot(*A["c"]) + abs(wb) * np.hypot(*B["c"])) * h
        d = np.hypot(*(ca - cb)) - move - A["r"] - B["r"] - A["eps"] - B["eps"]
        if d > 1: return d
        best = -math.inf
        for F, G, (tf, df, af, wf), (tg, dg, ag, wg) in ((A, B, po[A["part"]], po[B["part"]]), (B, A, po[B["part"]], po[A["part"]])):
            n = F["n"] @ rot(af).T; q = G["v"] @ rot(ag).T; u = tg - tf; du = dg - df
            z = u + q                                             # corner seen from the middle of F
            g = n @ z.T - F["h"][:, None]
            dz = du + wg * (q @ J.T); dn = wf * (n @ J.T)
            g1 = dn @ z.T + n @ dz.T
            far = np.hypot(*u) + np.hypot(*du) * h + np.hypot(*G["v"].T).max()
            g2 = wf * wf * far + 2 * abs(wf) * (np.hypot(*du) + abs(wg) * np.hypot(*G["v"].T).max()) + wg * wg * np.hypot(*G["v"].T).max()
            best = max(best, ((g - np.abs(g1) * h).min(1) - g2 * h * h / 2).max())
        return best - A["eps"] - B["eps"]
    for s in range(len(path) - 1):
        a = np.array(path[s], float); b = np.array(path[s + 1], float); dx = b - a; todo = [(0., 1., pairs)]
        while todo:
            lo, hi, ps = todo.pop(); count += 1; m = (lo + hi) / 2; h = (hi - lo) / 2; po = [pose(a + m * dx, dx, k) for k in range(len(P))]; left = []
            for A, B in ps:
                d = apart(A, B, po, h)
                if d < margin: left.append((A, B))
                else: clear = min(clear, d)
            if left:
                if hi - lo < least: return dict(ok=False, intervals=count, clearance=None, at=[s, m], parts=[P[left[0][0]["part"]]["name"], P[left[0][1]["part"]]["name"]])
                todo += [(lo, m, left), (m, hi, left)]
    return dict(ok=True, intervals=count, clearance=clear)


def solve(model, check=True, **opt):
    r = run(model, mode=0, **opt)
    if r["verdict"] == "solvable" and check:
        r["check"] = check_motion(model, r["path"])
        if not r["check"]["ok"]: raise AssertionError("The separate check refuses the motion: %s" % r["check"])
    return r


def critical(family, lo, hi, width, grows="bad", log=None, **opt):
    """family(s) is a model. Solvable at one end and impossible at the other. grows="bad": larger s is harder.
    Returns (last s proved solvable, first s proved impossible, runs)."""
    good, bad = (lo, hi) if grows == "bad" else (hi, lo); runs = []
    for s, want in ((good, "solvable"), (bad, "impossible")):
        v = solve(family(s), **opt); runs.append((s, v["verdict"], v["seconds"]))
        if v["verdict"] != want: raise ValueError("at %r the answer is %s, not %s" % (s, v["verdict"], want))
    def ask(s):
        v = solve(family(s), **opt); runs.append((s, v["verdict"], v["seconds"]))
        if log: log(s, v)
        return v["verdict"]
    lo_open = hi_open = None                       # undecided sizes next to the good and the bad end
    while abs(bad - good) > width and lo_open is None:
        m = (good + bad) / 2; v = ask(m)
        if v == "solvable": good = m
        elif v == "impossible": bad = m
        else: lo_open = hi_open = m
    if lo_open is not None:                        # close in on the undecided strip from both sides
        for _ in range(6):
            m = (good + lo_open) / 2; v = ask(m)
            if v == "solvable": good = m
            else: lo_open = m
            m = (bad + hi_open) / 2; v = ask(m)
            if v == "impossible": bad = m
            else: hi_open = m
    return good, bad, runs


# ---- Shapes ------------------------------------------------------------------------------------
def box(x0, y0, x1, y1, **k): return dict(poly=[[x0, y0], [x1, y0], [x1, y1], [x0, y1]], **k)
def room(x0, y0, x1, y1, wall=5, **k):
    """Four walls round an empty rectangle."""
    w = wall; return [box(x0 - w, y0 - w, x1 + w, y0, **k), box(x0 - w, y1, x1 + w, y1 + w, **k), box(x0 - w, y0, x0, y1, **k), box(x1, y0, x1 + w, y1, **k)]
def clean(loop):
    """Counterclockwise and without points on straight lines."""
    v = [list(map(float, p)) for p in loop]
    if sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(v, v[1:] + v[:1])) < 0: v.reverse()
    return v
def thin(loop, eps):
    """A convex outline through fewer of its own corners. Returns (poly, largest distance of a dropped corner)."""
    v = clean(loop); n = len(v); far = 0.
    def sag(i, k):                                  # corners strictly between i and i+k, distance from the chord
        a, b = np.array(v[i]), np.array(v[(i + k) % n]); d = (b - a) / np.hypot(*(b - a)); return max([0.] + [abs((v[(i + j) % n][0] - a[0]) * d[1] - (v[(i + j) % n][1] - a[1]) * d[0]) for j in range(1, k)])
    # start at the sharpest corner, then take the longest chord each time
    def bend(i): a, b, c = (np.array(v[(i + j) % n]) for j in (-1, 0, 1)); p, q = b - a, c - b; return math.atan2(p[0] * q[1] - p[1] * q[0], p @ q)
    s = max(range(n), key=bend); v = v[s:] + v[:s]; keep = [0]; i = 0
    while i < n:
        k = 1
        while i + k + 1 <= n and sag(i, k + 1) <= eps: k += 1
        far = max(far, sag(i, k)); i += k
        if i < n: keep.append(i)
    return [v[i] for i in keep], far
def thin_region(loop, eps):
    """A simple outline with fewer corners that stays inside the material. Round bulges are cut by chords,
    round hollows by lines of their own edges. Returns (poly, largest distance of lost material)."""
    v = [np.array(p) for p in clean(loop)]; n = len(v); cr = lambda a, b: a[0] * b[1] - a[1] * b[0]; far = 0.
    out = [cr(v[i] - v[i - 1], v[(i + 1) % n] - v[i]) > 0 for i in range(n)]       # corner sticks out
    if all(out): return thin(loop, eps)
    s = next(i for i in range(n) if out[i] and not out[i - 1]); v = v[s:] + v[:s]; out = out[s:] + out[:s]; keep = []; i = 0
    def seg(p, a, b): t = min(1, max(0, (p - a) @ (b - a) / ((b - a) @ (b - a)))); return np.hypot(*(p - a - t * (b - a)))
    while i < n:
        j = i
        while j + 1 < n and out[j + 1] == out[i]: j += 1
        if out[i]:
            keep.append(v[i]); k = i
            while k < j:
                m = k + 1; d = 0.
                while m < j:
                    e = max(seg(v[q], v[k], v[m + 1]) for q in range(k + 1, m + 1))
                    if e > eps: break
                    m += 1; d = e
                far = max(far, d); keep.append(v[m]); k = m
        else:                                            # edges i-1 .. j, edge e runs from v[e] to v[e+1]
            w = lambda q: v[q % n]; a = i - 1
            def cut(a, b):
                p, r, q, t = w(a), w(a + 1) - w(a), w(b), w(b + 1) - w(b); z = cr(r, t)
                if z > -1e-12: return None
                x = p + r * (cr(q - p, t) / z)
                return x, max([0.] + [min(seg(w(c), w(a + 1), x) if np.hypot(*(x - w(a + 1))) > 1e-12 else np.hypot(*(w(c) - x)), seg(w(c), x, w(b)) if np.hypot(*(x - w(b))) > 1e-12 else np.hypot(*(w(c) - x))) for c in range(a + 1, b + 1)])
            while a < j:
                b = a + 1; best = cut(a, b)
                while b < j:
                    c = cut(a, b + 1)
                    if c is None or c[1] > eps: break
                    best = c; b += 1
                keep.append(best[0]); far = max(far, best[1]); a = b
        i = j + 1
    return [list(map(float, p)) for p in keep], far
def convex_pieces(loop):
    """A simple outline as convex pieces without overlap: ears, then merge over every line that can go."""
    v = clean(loop); n = len(v); cr = lambda a, b, c: (v[b][0] - v[a][0]) * (v[c][1] - v[a][1]) - (v[b][1] - v[a][1]) * (v[c][0] - v[a][0]); left = list(range(n)); tri = []
    while len(left) > 3:
        best = None
        for k in range(len(left)):
            a, b, c = left[k - 1], left[k], left[(k + 1) % len(left)]; z = cr(a, b, c)
            if z <= 1e-12 or any(q not in (a, b, c) and cr(a, b, q) >= -1e-12 and cr(b, c, q) >= -1e-12 and cr(c, a, q) >= -1e-12 for q in left): continue
            d = math.dist(v[a], v[c])
            if best is None or d < best[0]: best = (d, k, (a, b, c))
        if best is None: raise ValueError("no ear")
        tri.append(list(best[2])); left.pop(best[1])
    tri.append(left); pcs = tri; again = True
    while again:
        again = False; edge = {}
        for k, p in enumerate(pcs):
            for a, b in zip(p, p[1:] + p[:1]): edge[a, b] = k
        for (a, b), k in sorted(edge.items(), key=lambda e: -math.dist(v[e[0][0]], v[e[0][1]])):
            m = edge.get((b, a))
            if m is None or m == k: continue
            p, q = pcs[k], pcs[m]; i = p.index(b); j = q.index(a); r = p[i:] + p[:i]; t = q[j:] + q[:j]; u = r + t[1:-1]
            # r runs b..a, t runs a..b
            if all(cr(u[x - 1], u[x], u[(x + 1) % len(u)]) > 1e-9 for x in range(len(u))): pcs = [x for y, x in enumerate(pcs) if y not in (k, m)] + [u]; again = True; break
    area = lambda w: sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(w, w[1:] + w[:1])) / 2
    out = [[v[i] for i in p] for p in pcs]; assert abs(sum(map(area, out)) - area(v)) < 1e-6 * max(1, abs(area(v))); return out
def outside(loop, depth=200.):
    """Everything outside a convex hole, one half plane for each edge."""
    v = clean(loop); out = []
    for a, b in zip(v, v[1:] + v[:1]):
        l = math.hypot(b[0] - a[0], b[1] - a[1]); t = ((b[0] - a[0]) / l, (b[1] - a[1]) / l); n = (t[1], -t[0]); m = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2); D = depth
        out.append([[m[0] + t[0] * D, m[1] + t[1] * D], [m[0] - t[0] * D, m[1] - t[1] * D], [m[0] - t[0] * D + n[0] * D, m[1] - t[1] * D + n[1] * D], [m[0] + t[0] * D + n[0] * D, m[1] + t[1] * D + n[1] * D]])
    return out
def moved(poly, x=0., y=0., a=0.):
    c, s = math.cos(a), math.sin(a); return [[c * p[0] - s * p[1] + x, s * p[0] + c * p[1] + y] for p in poly]


if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if not x.startswith("--")]; m = json.load(open(a[0]))
    r = run(m, mode=1, **m.get("options", {})) if "--map" in sys.argv else solve(m, **m.get("options", {}))
    print(json.dumps(r, indent=1))
