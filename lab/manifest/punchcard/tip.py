"""How close one end of the bar comes to slipping past a stop, on the meshes.

    node lab/manifest/punchcard/test.js meshes | py -3 -B lab/manifest/punchcard/tip.py

One dock is opened, slider 1 is held half way through its push and slider 3
stands at the wrong place, so the far end of the bar must stay up. The bar may
take any pose: along the tray, across it, up, down, and turned about all three
axes. The program looks for the pose with the least plastic inside plastic. Then
slider 3 and the card are lowered bit by bit, which stands for parts that print
too low. It is a search from many starts, so a 0 is a pose that fits and a
positive number is only the best that was found. About 25 s.
"""
import json, sys
from concurrent.futures import ProcessPoolExecutor
import manifold3d as m3, numpy as np, trimesh
from scipy.optimize import minimize

LOWER = (0, .1, .2, .3, .4, .5)
# x, lean across, twist, lean along, y, height, play of the three sliders
LIMIT = np.array([.6, 4, 1.2, 3, .6, 5, .35, .35, .35])
START = np.array([0, 2.3, 0, 0, 0, -2.2, 0, 0, 0])
SPREAD = np.array([.3, .7, .3, .8, .3, .8, .25, .25, .25])
ARM = 10  # the bar turns about a point this high


def solid(part, box=None, down=0):
    t = trimesh.Trimesh(np.array(part["v"]), np.array(part["f"]), process=True)
    m = m3.Manifold(m3.Mesh(np.array(t.vertices, np.float32), np.array(t.faces, np.uint32)))
    assert m.volume() > 0
    return (m ^ box if box else m).translate([0, 0, -down])


def least(job):
    data, lower, starts = job
    dock = next(i for i, d in enumerate(data["docks"]) if d["free"] == 0 and d["need"][1:] == [[0], [0]])
    x, step, up, drop = data["X"][dock], data["step"], data["high"], data["high"] - data["low"]
    box = m3.Manifold.cube([30, 400, 100], True).translate([x, 0, 0])
    bar = solid(data["bar"]).translate([0, 0, up - ARM])
    still = [solid(data["card"], box, lower), solid(data["tray"], box), solid(data["floor"], box)]
    sliders = [solid(s, box, lower * (i == 2)) for i, s in enumerate(data["sliders"])]

    def overlap(q, places):
        b = bar.rotate([q[1], q[3], q[2]]).translate([x + q[0], q[4], q[5] + ARM])
        return sum(max(0, (b ^ s).volume()) for s in still) + sum(
            max(0, (b ^ s.translate([0, places[i] + q[6 + i], 0])).volume()) for i, s in enumerate(sliders))

    level = np.zeros(9)
    assert overlap(level, [0, 0, 0]) < 1e-3, "the raised bar should be free"
    level[5] = -drop
    assert overlap(level, [step / 2, 0, 0]) < 1e-3, "the dropped bar should let slider 1 pass"
    assert overlap(level, [step / 2, 0, step]) > 10, "slider 3 should stop a level bar"

    def cost(q):
        inside = np.clip(q, -LIMIT, LIMIT)
        return overlap(inside, [step / 2, 0, step]) + 20 * np.abs(q - inside).sum()

    rng, best = np.random.default_rng(1), np.inf
    for _ in range(starts):
        q = min((START + SPREAD * rng.uniform(-1, 1, 9) for _ in range(40)), key=cost)
        for k in range(3):
            first = np.vstack([q] + [q + np.eye(9)[i] * SPREAD[i] * .5 / (k + 1) for i in range(9)])
            r = minimize(cost, q, method="Nelder-Mead", options=dict(maxiter=350, xatol=1e-4, fatol=1e-4, initial_simplex=first))
            q, best = r.x, min(best, r.fun)
        if best < 1e-3:
            break
    return best


if __name__ == "__main__":
    data = json.load(sys.stdin)
    with ProcessPoolExecutor(len(LOWER)) as pool:
        found = list(pool.map(least, [(data, v, 7) for v in LOWER]))
    for v, f in zip(LOWER, found):
        print(f"{v:.1f} mm lower: " + ("the end slips past" if f < .01 else f"held, at least {f:.2f} mm3 in the way"))
    assert found[0] > 1 and found[-1] < .01
