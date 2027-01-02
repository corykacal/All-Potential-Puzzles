"""How far does a wall of a real maze give when a pin is pressed against it? A flat stress calculation.

The upper bar is a plate with a maze cut through it. One maze and its surroundings are cut into squares of
half a millimetre (bilinear elements, plane stress). The plate is held halfway to the next maze on both sides. A pin presses on
two millimetres in the middle of a side of a closed place. Printed: the largest give, as a length divided by
push / (modulus * thickness of the plate), for every kit, with the long rims free and with the long rims held.
The truth lies between. The first counts for a light push, the second once the rims lean on their channel.

    python -B lab/crossbar_walls.py          needs numpy, scipy and node
"""
import json
import os
import subprocess

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu

HERE = os.path.dirname(os.path.abspath(__file__))
PITCH, LANE, RIM, NU = 9, 7, 4, .35


def stiffness(nu=NU):
    """Eight by eight stiffness of a square bilinear element with modulus and thickness one."""
    d = np.array([[1, nu, 0], [nu, 1, 0], [0, 0, (1 - nu) / 2]]) / (1 - nu * nu)
    out, g = np.zeros((8, 8)), 1 / np.sqrt(3)
    corner = np.array([(-1, -1), (1, -1), (1, 1), (-1, 1)])
    for s in (-g, g):
        for t in (-g, g):
            dn = np.array([[a * (1 + b * t) / 4, b * (1 + a * s) / 4] for a, b in corner])
            b = np.zeros((3, 8))
            b[0, ::2], b[1, 1::2], b[2, ::2], b[2, 1::2] = dn[:, 0], dn[:, 1], dn[:, 1], dn[:, 0]
            out += b.T @ d @ b
    return out


def inside(shape, x, y):
    """Which points lie in the hole, by counting crossings."""
    hit = np.zeros(x.shape, int)
    for ring in shape:
        ring = np.array(ring)
        for (ax, ay), (bx, by) in zip(ring, np.roll(ring, -1, 0)):
            if ay != by:
                over = (ay > y) != (by > y)
                hit += over & (x < ax + (y - ay) / (by - ay) * (bx - ax))
    return hit % 2 == 1


def give(maze, between, step=.5, nu=NU, rims=False):
    """Largest give over all sides of closed places that face an open place, and where. rims: the long rims are held too."""
    m, rule, mid = maze["m"], maze["rule"], (maze["m"] - 1) / 2
    wide, tall = (m - 1) * PITCH + LANE + between, (m - 1) * PITCH + LANE + 2 * RIM
    nx, ny = int(round(wide / step)), int(round(tall / step))
    x, y = (np.arange(nx) + .5) * step - nx * step / 2, (np.arange(ny) + .5) * step - ny * step / 2
    full = ~inside(maze["shape"], *np.meshgrid(x, y, indexing="ij"))
    node = np.arange((nx + 1) * (ny + 1)).reshape(nx + 1, ny + 1)
    i, j = np.nonzero(full)
    corners = np.stack([node[i, j], node[i + 1, j], node[i + 1, j + 1], node[i, j + 1]], 1)
    dof = np.stack([2 * corners, 2 * corners + 1], -1).reshape(-1, 8)
    k = stiffness(nu)
    a = coo_matrix((np.tile(k.ravel(), len(dof)), (np.repeat(dof, 8, 1).ravel(), np.tile(dof, (1, 8)).ravel())), (2 * node.size,) * 2).tocsc()
    held = np.zeros(2 * node.size, bool)
    held[dof.ravel()] = True                                                     # nodes that carry material
    ends = np.concatenate([node[0], node[-1]] + ([node[:, 0], node[:, -1]] if rims else []))
    held[2 * ends] = held[2 * ends + 1] = False
    keep = np.nonzero(held)[0]
    place = np.full(2 * node.size, -1)
    place[keep] = np.arange(len(keep))
    solve = splu(a[keep][:, keep])
    worst = (0, None)
    at = lambda u, v: (-(u - mid) * PITCH, (v - mid) * PITCH)
    for u in range(m):
        for v in range(m):
            if rule[u * m + v]:
                continue
            for axis, sign in ((0, 1), (0, -1), (1, 1), (1, -1)):
                w = (u - sign, v) if axis == 0 else (u, v + sign)
                if not (0 <= min(w) and max(w) < m and rule[w[0] * m + w[1]]):
                    continue
                c = at(u, v)
                p = [int(round((c[0] + nx * step / 2) / step)), int(round((c[1] + ny * step / 2) / step))]
                n = p[axis]                                                       # walk to the face
                cell = lambda n, o: full[(n, p[1] + o)] if axis == 0 else full[(p[0] + o, n)]
                while cell(n if sign > 0 else n - 1, 0):
                    n += sign
                reach = int(round(1 / step))
                patch = [node[n, p[1] + o] if axis == 0 else node[p[0] + o, n] for o in range(-reach, reach + 1)]
                load = place[2 * np.array(patch) + axis]
                load = load[load >= 0]
                f = np.zeros(len(keep))
                f[load] = 1 / len(load)
                d = solve.solve(f)[load].mean()
                if d > worst[0]:
                    worst = (d, (u, v, "xy"[axis]))
    return worst


if __name__ == "__main__":
    run = subprocess.run(["node", os.path.join(HERE, "crossbar_walls.js")], capture_output=True, text=True, check=True)
    best = {}
    for maze in json.loads(run.stdout):
      for rims in (False, True):
        d, where = give(maze, 2 * RIM + (8 if maze["kind"] == "flush" else 3) + .7, rims=rims)
        key = maze["kind"], maze["kit"] + 1, "rims held" if rims else "rims free"
        best[key] = max(best.get(key, (0,)), (round(d, 1), maze["bar"], maze["maze"], where))
    for key, value in best.items():
        print(*key, "largest give %.1f at bar %d, maze %d, place %s" % value)
