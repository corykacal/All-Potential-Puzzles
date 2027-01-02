"""Price of one tour that runs once around each of a few great circles.

Draft. No note describes it yet, see the README two folders up. Rounding is not
tracked, so "certified" below means up to floating point. Needs numpy.
Run: python -B partial/globe/globe_circles.py 3      (also 6; the run with 9 was never finished)

A repeatable play gives each arc of length l a signed roll b and costs at
least sqrt(l^2 + b^2). Around a face the rolls add up to its area minus 2 pi
times an integer k, and the integers add up to two. For numbers u on the faces
with |u_left - u_right| <= 1 along every arc, weak duality gives
    sum sqrt(l^2 + b^2) >= sum u (area - 2 pi k) + sum l sqrt(1 - (u_left - u_right)^2).
Every bound below is a value of the right side, so an inexact solver is harmless.
"""

import itertools
import math
import sys

import numpy as np

AXES = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
DIAGONALS = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
SETS = {3: (AXES, 1.2071), 6: (DIAGONALS, 1.2585), 9: (AXES + DIAGONALS, 1.2782)}


def arrangement(normals):
    """Arc lengths, signed face-arc incidence and face areas."""
    normals = [np.array(n) / np.linalg.norm(n) for n in normals]
    points, on = [], [set() for _ in normals]
    for (i, a), (j, b) in itertools.combinations(enumerate(normals), 2):
        cross = np.cross(a, b) / np.linalg.norm(np.cross(a, b))
        for p in (cross, -cross):
            index = next((k for k, q in enumerate(points) if np.linalg.norm(p - q) < 1e-7), len(points))
            if index == len(points):
                points.append(p)
            on[i].add(index)
            on[j].add(index)
    lengths, darts = [], []          # dart 2e runs along arc e, dart 2e+1 back
    for n, members in zip(normals, on):
        first = points[min(members)]
        angle = {v: math.atan2(points[v] @ np.cross(n, first), points[v] @ first) for v in members}
        ring = sorted(members, key=angle.get)
        for v, w in zip(ring, ring[1:] + ring[:1]):
            lengths.append(math.acos(max(-1, min(1, points[v] @ points[w]))))
            darts += [(v, w, np.cross(n, points[v])), (w, v, -np.cross(n, points[w]))]
    leaving = {}
    for d, (v, _, t) in enumerate(darts):
        leaving.setdefault(v, []).append(d)
    turn = {}
    for v, ds in leaving.items():
        t0 = darts[ds[0]][2]
        ds.sort(key=lambda d: math.atan2(darts[d][2] @ np.cross(points[v], t0), darts[d][2] @ t0))
        for k, d in enumerate(ds):
            turn[d ^ 1] = ds[k - 1]  # keep the face on the left
    face, areas = {}, []
    for start in range(len(darts)):
        if start in face:
            continue
        d, angles, corners = start, 0.0, 0
        while d not in face:
            face[d] = len(areas)
            e, p = turn[d], points[darts[d][1]]
            a, b = darts[e][2], darts[d ^ 1][2]
            angles += math.atan2(np.cross(a, b) @ p, a @ b) % (2 * math.pi)
            corners, d = corners + 1, e
        areas.append(angles - (corners - 2) * math.pi)
    incidence = np.zeros((len(areas), len(lengths)))
    for d, f in face.items():
        incidence[f, d // 2] += 1 if d % 2 == 0 else -1
    if len(points) - len(lengths) + len(areas) != 2 or abs(sum(areas) - 4 * math.pi) > 1e-9:
        raise ArithmeticError("Arrangement is not a sphere")
    return np.array(lengths), incidence, np.array(areas)


def dual_bound(lengths, rows, net):
    """Certified lower bound on sum sqrt(l^2+b^2) - sum l subject to rows @ b = net."""
    used = np.abs(rows).sum(0) > 0
    l, a = lengths[used], rows[:, used]
    b = np.linalg.lstsq(a, net, rcond=None)[0]
    _, s, vt = np.linalg.svd(a)
    free = vt[(s > 1e-9).sum():].T
    cost = np.hypot(l, b).sum()
    for _ in range(60):
        h = np.hypot(l, b)
        grad = free.T @ (b / h)
        if np.abs(grad).max(initial=0) < 1e-11:
            break
        step = -free @ np.linalg.solve(free.T @ ((l * l / h**3)[:, None] * free), grad)
        size = 1.0
        while np.hypot(l, b + size * step).sum() > cost and size > 1e-9:
            size /= 2
        b = b + size * step
        cost = np.hypot(l, b).sum()
    u = np.linalg.lstsq(a.T, b / np.hypot(l, b), rcond=None)[0]
    jump = a.T @ u
    u, jump = (v / max(1.0, np.abs(jump).max()) for v in (u, jump))
    return u @ net + (l * (np.sqrt(np.maximum(0, 1 - jump**2)) - 1)).sum()


def certify(normals, target):
    """Check every integer pattern. Returns the least certified factor of a full pattern."""
    lengths, rows, areas = arrangement(normals)
    n, total = len(areas), lengths.sum()
    room = (target - 1) * total
    near = [set(np.flatnonzero(rows[:, rows[f] != 0].any(1))) - {f} for f in range(n)]

    def bound(pattern):
        fs, ks = zip(*pattern)
        return dual_bound(lengths, rows[list(fs)], areas[list(fs)] - 2 * math.pi * np.array(ks))

    # The cost of one face grows with |area - 2 pi k|, so the scan over k can stop.
    values = []
    for sign in (1, -1):
        k = sign
        while min(bound([(f, k)]) for f in range(n)) < room:
            values.append(k)
            k += sign
    layer = {((f, k),): bound([(f, k)]) for f in range(n) for k in values}
    layer = {p: c for p, c in layer.items() if c < room}
    clusters = {}
    while layer:                      # connected sets of charged faces
        clusters.update(layer)
        larger = {tuple(sorted(p + ((g, k),))) for p in layer
                  for g in set().union(*(near[f] for f, _ in p)) - {f for f, _ in p} for k in values}
        layer = {p: c for p in larger if (c := bound(p)) < room}
    items = [(c, p, {f for f, _ in p}, set().union(*(near[f] for f, _ in p)), sum(k for _, k in p))
             for p, c in sorted(clusters.items(), key=lambda t: t[1])]
    least, count = math.inf, 0

    def combine(start, pattern, cost, closed, charge):
        nonlocal least, count
        if charge == 2:
            full = dict(pattern)
            count += 1
            least = min(least, 1 + bound([(f, full.get(f, 0)) for f in range(n)]) / total)
        for i in range(start, len(items)):
            c, p, own, border, q = items[i]
            if cost + c >= room:
                break
            if not own & closed:
                combine(i + 1, pattern + p, cost + c, closed | own | border, charge + q)

    combine(0, (), 0.0, set(), 0)
    return {"circles": len(normals), "arcs": len(lengths), "faces": n, "clusters": len(clusters),
            "full patterns": count, "least": least, "target": target, "certified": least >= target}


if __name__ == "__main__":
    print(certify(*SETS[int(sys.argv[1])]))
