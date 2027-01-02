import json, sys, math
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Circle, Polygon
BG, GR, BAR, INK = "#e9e4d8", "#8d8573", "#1f4fa3", "#222"
def unrolled(ax, J, i, w=0, b=None, bars=True, lw=11):
    N, R, A = J["columns"], J["rows"], J["barAngles"]; off = 3      # shift so the front sits near the middle
    X = lambda c: (c + w + off) % N
    ax.add_patch(Rectangle((-.5, -.75), N, R + .5, fc=BG, ec=INK, lw=1.2))
    for (c, r), (c2, r2) in J["mazes"][i]["edges"]:
        x, y = X(c), X(c2)
        if r == r2 and y != x + 1: segs = [((x, x+.5), (r, r)), ((y-.5, y), (r, r))]
        else: segs = [((x, y), (r, r2))]
        for s in segs: ax.plot(*s, color=GR, lw=lw, solid_capstyle="round", zorder=2)
    if bars:
        for a, q in zip(A, b or [0]*len(A)):
            x = (a + off) % N
            ax.add_patch(Rectangle((x+.5-.17, -.95), .34, R + .9, fc=BAR, ec="none", alpha=.85, zorder=3))
            ax.add_patch(Rectangle((x, q-.2), .5, .4, fc=BAR, ec="none", alpha=.85, zorder=3)); ax.add_patch(Circle((x, q), .24, fc=BAR, ec="white", lw=1.5, zorder=4))
    ax.set_xlim(-.6, N-.4); ax.set_ylim(R+.05, -1.05); ax.set_aspect("equal"); ax.axis("off")
J = json.load(open("best_layout.json")); w = J["stats"]["start"]["w"]
f = plt.figure(figsize=(17, 9.5)); gs = f.add_gridspec(2, 3, width_ratios=[3.1, 1.25, 1.25], wspace=.08, hspace=.12)
for k, i in enumerate([1, 0]):
    ax = f.add_subplot(gs[k, 0]); unrolled(ax, J, i, w[i]); ax.set_title(f"{'Upper' if i else 'Lower'} wheel unrolled, start (left and right edges join)", fontsize=12)
# front elevation, mm
ax = f.add_subplot(gs[:, 1]); r0 = 27
def box(z, h, r, c): ax.add_patch(Rectangle((-r, z), 2*r, h, fc=c, ec=INK, lw=1))
box(0, 34, 34, "#cfc8b6"); box(34, 40, r0, BG); box(74, 4, 34, "#cfc8b6"); box(78, 40, r0, BG); box(118, 6, 34, "#cfc8b6"); box(124, 4, 33, "#f4b860")
for i, z0 in ((0, 34), (1, 78)):
    zr = lambda r: z0 + 40 - 7 - 9*r
    for (c, r), (c2, r2) in J["mazes"][i]["edges"]:
        t1 = (c + w[i] - 2)*30; t2 = t1 + (30 if r == r2 else 0); pts = [(r0*math.sin(math.radians(t1+(t2-t1)*k/8)), zr(r)+(zr(r2)-zr(r))*k/8) for k in range(9) if math.cos(math.radians(t1+(t2-t1)*k/8)) > .02]
        if pts: ax.plot(*zip(*pts), color=GR, lw=6, solid_capstyle="round")
for a in J["barAngles"]:
    t = math.radians((a-2)*30); s = t + math.radians(15); x = 29.5*math.sin(s)
    ax.add_patch(Rectangle((x-2.2*max(.5, math.cos(s)), 28), 4.4*max(.5, math.cos(s)), 122, fc=BAR, ec="white", lw=.6, zorder=4))
    for z0 in (34, 78):
        y = z0+33; xp = 29.5*math.sin(t); ax.plot([xp, x], [y, y], color=BAR, lw=7, zorder=4, solid_capstyle="round")
for z, t in ((15, "foot (holds bar ends)"), (54, "lower wheel"), (76, "middle guide"), (98, "upper wheel"), (121, "top guide"), (126, "twist-off lid"), (143, "pegs up = start")): ax.annotate(t, (35, z), fontsize=9.5, va="center")
ax.set_xlim(-37, 72); ax.set_ylim(-3, 155); ax.set_aspect("equal"); ax.axis("off"); ax.set_title("Front at start", fontsize=12)
# groove section
ax = f.add_subplot(gs[0, 2]); d = 2.4
ax.add_patch(Polygon([(0, 0), (4.8, 0), (4.8, 4.2), (2.4, 4.2), (2.4, 9.2), (4.8, 11.4), (4.8, 15), (0, 15)], fc=BG, ec=INK))
ax.add_patch(Rectangle((2.7, 4.5), 2.7, 4.4, fc=BAR)); ax.add_patch(Rectangle((5.4, 3.7), 4, 6, fc=BAR, alpha=.8)); ax.add_patch(Rectangle((5.4, 0), 4, 15, fc=BAR, alpha=.35))
for xy, t in (((.1, 12.5), "roof slopes up 2.2\nover 2.4 deep:\nno supports"), ((.1, 2), "flat floor"), ((9.7, 6.7), "pin 4.4 dia\non side arm")): ax.text(*xy, t, fontsize=9, va="center")
ax.set_xlim(-.5, 16); ax.set_ylim(-.5, 15.5); ax.set_aspect("equal"); ax.axis("off"); ax.set_title("Groove section, mm (outside at right)", fontsize=11)
ax = f.add_subplot(gs[1, 2]); ax.axis("off"); s = J["stats"]
ax.text(0, .95, f"Hard board, seed {J['seed']}\n{s['hand']} hand moves, {s['clicks']} clicks\n{s['component']} reachable poses\n\nTurn a wheel: both of its\ngrooves must run sideways\nat all three pins.\nSlide a bar: the groove must\nrun up/down at its pin in\nboth wheels.\n\nWin: all three pegs pushed\nflush, so the lid can twist.".replace("both of its\ngrooves must run sideways\nat all three pins", "its groove\nmust run sideways at all\nthree pins"), va="top", fontsize=12)
f.savefig("schematic.png", dpi=95, bbox_inches="tight", facecolor="white")
f, axs = plt.subplots(4, 2, figsize=(15, 13))
for k, n in enumerate(["level1_easy", "level2_medium", "level3_hard", "level4_expert"]):
    J = json.load(open(n+".json"))
    for q, i in enumerate((0, 1)): unrolled(axs[k][q], J, i, J["stats"]["start"]["w"][i], lw=7); axs[k][q].set_title(f"{J['level']}, {J['stats']['hand']} hand moves: {'upper' if i else 'lower'} wheel", fontsize=11)
f.tight_layout(); f.savefig("levels.png", dpi=80, facecolor="white")
