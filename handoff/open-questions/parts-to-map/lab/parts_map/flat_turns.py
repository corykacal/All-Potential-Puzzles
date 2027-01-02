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


if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if not x.startswith("--")]; m = json.load(open(a[0]))
    r = run(m, mode=1, **m.get("options", {})) if "--map" in sys.argv else solve(m, **m.get("options", {}))
    print(json.dumps(r, indent=1))
