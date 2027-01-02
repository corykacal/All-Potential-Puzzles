#!/usr/bin/env python3
"""Schematic PNG from the exported solids and the layout. render.py layout.json stl_dir out.png"""
import json, sys, glob, os, numpy as np, trimesh, matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Circle
L = json.load(open(sys.argv[1])); S = {os.path.basename(f)[:-4]: trimesh.load(f) for f in glob.glob(sys.argv[2] + "/*.stl")}
COL = dict(wheel=(.93, .62, .22), bar=(.22, .36, .78), plate=(.62, .66, .72), core=(.5, .5, .5), hoop=(.42, .46, .54), plug=(.75, .2, .2), gem=(.15, .85, .6))
def rast(items, az, el, W=900, H=1150, scale=6.6, ctr=(0, 0, 36)):
    a, e = np.radians(az), np.radians(el); R = np.array([[-np.sin(a), np.cos(a), 0], [-np.sin(e) * np.cos(a), -np.sin(e) * np.sin(a), np.cos(e)], [np.cos(e) * np.cos(a), np.cos(e) * np.sin(a), np.sin(e)]])
    img = np.ones((H, W, 3)); Z = np.full((H, W), -1e9); li = np.array([-.35, .5, .8]); li = li / np.linalg.norm(li)
    for V, Fc, c in items:
        P = (V - ctr) @ R.T; X = P[:, 0] * scale + W / 2; Y = H / 2 - P[:, 1] * scale; N = np.cross(P[Fc[:, 1]] - P[Fc[:, 0]], P[Fc[:, 2]] - P[Fc[:, 0]]); n = np.linalg.norm(N, axis=1)
        for t, f in enumerate(Fc):
            if n[t] < 1e-9 or N[t, 2] <= 0: continue
            x, y, z = X[f], Y[f], P[f, 2]; x0, x1, y0, y1 = max(0, int(x.min())), min(W - 1, int(x.max()) + 1), max(0, int(y.min())), min(H - 1, int(y.max()) + 1)
            if x0 > x1 or y0 > y1: continue
            gx, gy = np.meshgrid(np.arange(x0, x1 + 1), np.arange(y0, y1 + 1)); d = (y[1] - y[2]) * (x[0] - x[2]) + (x[2] - x[1]) * (y[0] - y[2])
            if abs(d) < 1e-9: continue
            u = ((y[1] - y[2]) * (gx - x[2]) + (x[2] - x[1]) * (gy - y[2])) / d; v = ((y[2] - y[0]) * (gx - x[2]) + (x[0] - x[2]) * (gy - y[2])) / d; w = 1 - u - v
            zz = u * z[0] + v * z[1] + w * z[2]; m = (u >= -1e-6) & (v >= -1e-6) & (w >= -1e-6) & (zz > Z[y0:y1 + 1, x0:x1 + 1]); s = .38 + .62 * max(0, N[t] @ li / n[t])
            Z[y0:y1 + 1, x0:x1 + 1][m] = zz[m]; img[y0:y1 + 1, x0:x1 + 1][m] = np.array(c) * s
    e = (np.abs(np.diff(Z, axis=0, prepend=Z[:1])) > 1.2) | (np.abs(np.diff(Z, axis=1, prepend=Z[:, :1])) > 1.2); img[e] *= .35; return img
key = lambda n: next(k for k in COL if k in n)
gem = trimesh.creation.icosphere(subdivisions=3, radius=8); g = np.radians(60 * (L["pocket"][0] + .5)); gem.apply_translation([20 * np.cos(g), 20 * np.sin(g), 62])
az = 60 * (L["pocket"][0] + .5) + 12
A = [(m.vertices, m.faces, COL[key(n)]) for n, m in S.items()] + [(gem.vertices, gem.faces, COL["gem"])]
def moved(m, d): return m.vertices + np.array(d)
B = []
for n, m in S.items():
    if "wheel" in n: B.append((moved(m, [0, 0, (1.5 - int(n[5])) * 18]), m.faces, COL["wheel"]))
    if "bar" in n: q = np.radians(60 * L["sites"][int(n[3])]); B.append((moved(m, [38 * np.cos(q), 38 * np.sin(q), 0]), m.faces, COL["bar"]))
fig = plt.figure(figsize=(17, 10), dpi=100); fig.suptitle(f"Lantern C, seed {L['seed']} {L['levelName']}: {L['clicks']} clicks, {L['hands']} hand moves. Turn the gem's wheel over the next pocket and it drops.", fontsize=14)
ax = fig.add_axes([.01, .02, .3, .9]); ax.imshow(rast(A, az, 16)); ax.axis("off"); ax.set_title("Assembled at the start (top plug on)")
ax = fig.add_axes([.31, .02, .3, .9]); ax.imshow(rast(B, az, 16, scale=5)); ax.axis("off"); ax.set_title("Wheels and bars pulled apart")
ax = fig.add_axes([.65, .09, .33, .8]); ax.set_title("Unrolled start: orange rim blocks, blue teeth, pockets"); ax.set_xlim(-20, 345); ax.set_ylim(-22, 84); ax.set_xticks(range(0, 360, 60)); ax.set_xlabel("degrees round the lantern"); ax.set_ylabel("height, mm")
for i in range(4):
    z = (3 - i) * 18; ax.add_patch(Rectangle((-20, z), 365, 17.6, fc="#fbf1e2", ec="#999", lw=.8))
    for s in range(6):
        if L["solid"][i] >> s & 1:
            r = (s + 1) % 6; w = 60 if L["solid"][i] >> r & 1 else 36.5; lw = 30 if L["solid"][i] >> (s - 1) % 6 & 1 else 36.5; w = min(w, 30) if w == 60 else w
            for o in (-360, 0, 360): ax.add_patch(Rectangle((60 * s - lw + o, z), lw + w, 4.5, fc="#ed9e38", ec="none"))
    a = 60 * L["pocket"][i] + 30; ax.add_patch(Rectangle((a - 12, z + 4.5), 24, 13.1, fc="white", ec="#333")); ax.text(a, z + 11, "gem" if i == 0 else "pocket", ha="center", va="center", fontsize=8)
    if i == 0: ax.add_patch(Circle((a, z + 10.5), 7, fc="#26d99a", alpha=.5))
for j, s in enumerate(L["sites"]):
    ax.add_patch(Rectangle((60 * s - 2, -20), 4, 102, fc="#385cc7", alpha=.35))
    for i in range(4):
        for b in range(3):
            if L["teeth"][i][j] >> b & 1: ax.add_patch(Rectangle((60 * s - 8, (3 - i) * 18 - 6 * b), 16, 4.5, fc="#385cc7", ec="k", lw=.6))
e = 60 * L["exit"] + 30; ax.add_patch(Rectangle((e - 12, -9), 24, 8, fc="#26d99a", ec="#333")); ax.text(e, -5, "exit", ha="center", va="center", fontsize=8); ax.set_clip_on(True)
fig.savefig(sys.argv[3])
