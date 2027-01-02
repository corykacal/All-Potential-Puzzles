"""python3 draw.py out.png layout.json ...   pictures of the four mazes, start (ring) and home (disc)."""
import json, sys, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
names = sys.argv[2:]
cols = min(6, len(names)); rows = -(-len(names) // cols)
fig, axes = plt.subplots(rows, cols, figsize=(3 * cols, 3.2 * rows), squeeze=False)
for a in axes.flat: a.axis("off")
for a, f in zip(axes.flat, names):
    y = json.load(open(f)); n = y["n"]
    for i in range(2):
        for j in range(2):
            x0, y0 = j * (n + .5), i * (n + .5)
            a.add_patch(plt.Rectangle((x0 - .6, y0 - .6), n + .2, n + .2, fc="#4f81bd" if i == 0 else "#c0504d"))
            for (c, r), (c2, r2) in y["mazes"][f"h{i}v{j}"]["edges"]:
                a.plot([x0 + c, x0 + c2], [y0 + r, y0 + r2], c="#23303a", lw=11, solid_capstyle="round")
            for k, kw in (("home", dict(c="#ffd21f", ms=10)), ("start", dict(mfc="none", mec="w", ms=8, mew=2))):
                a.plot(x0 + n - 1 - y[k][i], y0 + y[k][2 + j], "o", **kw)
    a.set_xlim(-.8, 2 * n + .1); a.set_ylim(2 * n + .1, -.8); a.set_aspect("equal")
    a.set_title(f"{f.split('/')[-1][:-5]}: {y['solution']['slides']} slides", fontsize=9)
plt.tight_layout(); plt.savefig(sys.argv[1], dpi=70)
