#!/usr/bin/env python3
"""Planted-fault tests: every tool must pass the good model and catch each fault for the right reason."""
import json, os, shutil, subprocess, sys, tempfile
import numpy as np, trimesh, manifold3d as m3
H = os.path.dirname(os.path.abspath(__file__)); T = tempfile.mkdtemp(prefix="shared_test_"); bad = 0
M = m3.Manifold
def box(x, y, z, at=(0, 0, 0)): return M.cube((x, y, z)).translate(at)
def save(d, n, m):
    os.makedirs(f"{T}/{d}", exist_ok=True)
    if isinstance(m, M): q = m.to_mesh(); m = trimesh.Trimesh(q.vert_properties[:, :3], q.tri_verts)
    m.export(f"{T}/{d}/{n}.stl"); return m
def run(tool, *a):
    p = subprocess.run([sys.executable, f"{H}/{tool}", *a], capture_output=True, text=True); return p.returncode, p.stdout + p.stderr
def expect(name, got, code, *words):
    global bad
    ok = got[0] == code and all(w in got[1] for w in words); bad += not ok
    print("ok  " if ok else "BAD ", name); 
    if not ok: print(f"   wanted exit {code} with {words}, got {got[0]}:\n{got[1]}")

# tray: channel 20.7 wide, with end stop at x=60; slider 20 wide, 30 long, travels x 0..29
def tray(gap=.35): return box(64, 30, 10) - box(60 - 0, 20 + 2 * gap, 20, (-1, 5, 3))
slider = box(30, 20, 6, (0, 5.35, 3.35))
base = {"parts": {"tray": "tray.stl", "slider": "slider.stl"},
  "states": [{"label": "in", "poses": {}}, {"label": "out", "poses": {"slider": {"t": [28, 0, 0]}}}],
  "sweeps": [{"label": "slide", "from": "in", "to": "out", "steps": 5}],
  "must_collide": [{"label": "end stop", "from": "out", "to": {"slider": {"t": [34, 0, 0]}}, "steps": 3, "by": ["slider", "tray"]}],
  "assembly": [{"part": "slider", "direction": [0, 0, -1], "distance": 12}]}
def case(d, tr=None, sl=None, **kw):
    save(d, "tray", tr or tray()); save(d, "slider", sl or slider); json.dump({**base, **kw}, open(f"{T}/{d}/motion.json", "w")); return run("check.py", f"{T}/{d}")
expect("check: good model passes", case("good"), 0, "min_gap_mm=0.35")
leak = save("x", "l", slider); leak.update_faces(np.arange(len(leak.faces)) > 0)
expect("check: leaking mesh", case("leak", sl=leak), 1, "watertight=False")
inv = save("x", "l", slider); inv.invert()
expect("check: inside-out mesh", case("inv", sl=inv), 1, "volume=-")
expect("check: two loose bodies", case("two", sl=slider + box(2, 2, 2, (0, 0, 40))), 1, "solids=2")
expect("check: overlap in a state", case("hit", sl=slider + box(2, 4, 4, (10, 3, 4))), 1, "FAIL  state")
post = tray() + box(.6, 4, 12, (20, 12, 0))
expect("check: thin post hit only mid-sweep", case("mid", tr=post, sl=box(10, 20, 6, (0, 5.35, 3.35))), 1, "PASS  state        out", "FAIL  sweep")
expect("check: too tight fit", case("tight", tr=box(64, 30, 10) - box(60, 20.2, 20, (-1, 5.25, 3))), 1, "FAIL  clearance", "min_gap_mm=0.1")
expect("check: stop missing, move not blocked", case("nostop", tr=box(64, 30, 10) - box(90, 20.7, 20, (-1, 5, 3))), 1, "FAIL  must_collide", "blocked=False")
expect("check: lid in the way of insertion", case("lid", tr=tray() + box(20, 30, 3, (20, 0, 9.7))), 1, "FAIL  assembly")
expect("check: start collision cannot count as a block", case("vac", must_collide=[{"label": "v", "from": {"slider": {"t": [33, 0, 0]}}, "to": {"slider": {"t": [36, 0, 0]}}}]), 1, "proves nothing")
expect("check: typo in part name is an error", case("typo", sweeps=[{"label": "s", "from": "in", "to": {"slidr": {"t": [5, 0, 0]}}}]), 2, "slidr")
expect("check: mirrored pose is an error", case("mir", states=[{"label": "in", "poses": {"slider": [[-1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]}}, base["states"][1]]), 2, "rigid")
expect("check: part too big", case("big", tr=tray() + box(300, 230, 3)), 1, "fits_bed=False")
# wheel with a key on a 20 mm arm: full turn passes a fixed tooth that no endpoint touches
wheel = M.cylinder(5, 20, 20, 64) + box(4, 4, 5, (18, -2, 0)); tooth = box(4, 3, 5, (-25, -1.5, 0))
def spin(d, to, tooth=tooth):
    save(d, "w", wheel); save(d, "t", tooth)
    json.dump({"parts": {"w": "w.stl", "t": "t.stl"}, "states": [{"label": "a", "poses": {}}], "sweeps": [{"label": "turn", "from": "a", "to": {"w": {"rz": to, "about": [0, 0, 0]}}, "steps": 2}]}, open(f"{T}/{d}/motion.json", "w")); return run("check.py", f"{T}/{d}")
expect("check: full turn hits tooth at half way", spin("sp1", 360), 1, "FAIL  sweep", "PASS  state")
expect("check: turn short of tooth is clear", spin("sp2", 150), 0, "PASS  sweep")

def pr(n, m, *a): save("p", n, m); return run("printability.py", f"{T}/p/{n}.stl", *a)
expect("print: plain block", pr("block", box(30, 30, 10)), 0, "overhang_mm2=0", "islands=0", "min_wall_mm=>=3")
expect("print: 8 mm bridge ok", pr("br", box(20, 20, 10) - box(8, 30, 6, (6, -5, 0))), 0, "longest_bridge_mm=8.0", "overhang_mm2=0")
expect("print: 30 mm bridge fails", pr("br2", box(40, 20, 10) - box(30, 30, 6, (5, -5, 0))), 1, "bridge 30.0 mm")
expect("print: ledge 5 mm fails", pr("led", box(20, 20, 10) + box(25, 20, 4, (0, 0, 6))), 1, "reach 5.0", "overhang_mm2=100")
cone = lambda r1: M.cylinder(5, 10, r1, 96)
expect("print: 45 deg cone ok", pr("c45", cone(15)), 0, "overhang_mm2=0")
expect("print: 60 deg cone fails", pr("c60", cone(18.66)), 1, "unsupported overhang")
expect("print: floating island", pr("isl", box(20, 20, 10) + box(5, 20, 20, (20, 0, 0)) + box(20, 20, 4, (0, 0, 16)) + box(3, 3, 3, (5, 5, 13))), 1, "loose island", "z=13.0")
expect("print: 0.8 mm wall fails", pr("thin", box(20, 20, 2) + box(.8, 20, 10)), 1, "wall thinner than")
expect("print: 1.3 mm wall ok", pr("ok13", box(20, 20, 2) + box(1.3, 20, 10)), 0, "min_wall_mm=1.2-1.6")
expect("print: thin neck between pads", pr("neck", box(10, 10, 5) + box(10, 10, 5, (11, 0, 0)) + box(3, .9, 5, (9, 4, 0))), 1, "wall thinner than")
expect("print: dome is not a thin wall", pr("dome", M.sphere(10, 64) ^ box(40, 40, 40, (-20, -20, 0))), 0, "islands=0")
expect("print: counterbore ring on a hole", pr("cb", box(30, 30, 10) - M.cylinder(5, 10, 10, 64).translate((15, 15, 0)) - M.cylinder(20, 3, 3, 64).translate((15, 15, 0))), 1, "unsupported overhang")
expect("print: thin floor warned", pr("fl", box(30, 30, .4) + (box(30, 30, 8) - box(26, 26, 20, (2, 2, -1)))), 0, "floor/skin thinner")
expect("print: 250 mm part fails bed", pr("big", box(250, 10, 5)), 1, "exceeds 220")
expect("print: leaning part tips", pr("tip", M.hull(box(6, 6, 1) + box(6, 6, 1, (28, 0, 30)))+box(20,6,8,(26,0,30))), 1, "tips over")
shutil.rmtree(T); print("\nALL GOOD" if not bad else f"\n{bad} BAD"); sys.exit(bool(bad))
