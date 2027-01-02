"""Second check of Punchcard. It reads the finished meshes, not the lists of
rectangles they were drawn from.

    node lab/manifest/punchcard/test.js meshes | py -3 -B lab/manifest/punchcard/meshes.py

Every part is cut into a grid of small cubes. Sliding the prong and the foot
over the grid gives every place where plastic meets plastic. A flood fill then
finds which positions of the sliders each hole joins. One layer of cubes is
taken off the bar first, so the check allows a little more than the plastic.
"""
import itertools, json, sys
import numpy as np
from scipy import ndimage, signal
from shapely import contains_xy
import trimesh

GRID = 0.25


def solid(part, lo, hi):
    """Cubes of a part whose centre lies in the plastic, over the box lo..hi."""
    mesh = trimesh.Trimesh(np.array(part["v"]), np.array(part["f"]), process=True)
    n = np.round((np.array(hi) - lo) / GRID).astype(int)
    x, y, z = (lo[k] + GRID * (np.arange(n[k]) + .5) for k in range(3))
    out = np.zeros(n, bool)
    gx, gy = np.meshgrid(x, y, indexing="ij")
    for k, cut in enumerate(mesh.section_multiplane([0, 0, 0], [0, 0, 1], z + 1e-4)):
        if cut is None:
            continue
        for poly in cut.polygons_full:
            moved = cut.metadata["to_3D"]
            out[:, :, k] |= contains_xy(poly, gx - moved[0, 3], gy - moved[1, 3])
    return out


def thinner(a):
    return ndimage.binary_erosion(np.pad(a, 1), np.ones((3, 3, 3)))[1:-1, 1:-1, 1:-1]


def meets(still, moving):
    """meets[i,j,k] says whether `moving` shifted by i,j,k cubes hits `still`."""
    hit = signal.fftconvolve(still.astype(np.float32), moving[::-1, ::-1, ::-1].astype(np.float32), "full")
    return hit > .5


def main():
    data = json.load(sys.stdin)
    X, step, n = data["X"], data["step"], len(data["sliders"])
    low, high = data["low"], data["high"]
    # Room to move: x along the tray, h up and t across.
    xs = np.arange(round((X[0] - .8) / GRID), round((X[-1] + 2) / GRID) + 1)
    hs = np.arange(round((low - .3) / GRID), round((high + .4) / GRID) + 1)
    ts = np.arange(-1, round(step / GRID) + 2)

    def clash(still, moving, slide):
        # Both parts sit at the same zero. moving shifts by x and h, still by slide.
        a, b = still["part"], moving["part"]
        box = lambda p: (GRID * np.floor(np.min(p["v"], 0) / GRID - 1), GRID * np.ceil(np.max(p["v"], 0) / GRID + 1))
        (la, ha), (lb, hb) = box(a), box(b)
        A, B = solid(a, la, ha), thinner(solid(b, lb, hb))
        hit = meets(A, B)
        zero = np.round((la - lb) / GRID).astype(int)
        # shift s of moving against still lies at index s - (la - lb) + size(B) - 1
        ix = lambda s, k: s - zero[k] + B.shape[k] - 1
        out = np.zeros((len(xs), len(hs), len(slide)), bool)
        for c, t in enumerate(slide):
            i, j, k = ix(xs, 0), ix(-t, 1), ix(hs, 2)
            ok = lambda v, m: (v >= 0) & (v < hit.shape[m])
            if 0 <= j < hit.shape[1]:
                sub = np.zeros((len(xs), len(hs)), bool)
                ii, kk = ok(i, 0), ok(k, 2)
                sub[np.ix_(ii, kk)] = hit[np.ix_(i[ii], [j], k[kk])][:, 0, :]
                out[:, :, c] = sub
        return out

    free = [~clash({"part": s}, {"part": p}, ts) for s, p in ((s, data["bar"]) for s in data["sliders"])]
    foot = ~clash({"part": data["card"]}, {"part": data["bar"]}, np.array([0]))[:, :, 0]
    # Separate intervals of every slider over each (x, h), numbered from 1.
    runs = []
    for f in free:
        begin = f & ~np.pad(f, ((0, 0), (0, 0), (1, 0)))[:, :, :-1]
        runs.append(np.cumsum(begin, 2) * f)
    top = [r.max(2) for r in runs]
    up, number, where = [], {}, []

    def find(a):
        while up[a] != a:
            up[a] = up[up[a]]
            a = up[a]
        return a

    for i, j in zip(*np.nonzero(foot)):
        for k in itertools.product(*[range(1, t[i, j] + 1) for t in top]):
            number[(i, j) + k] = len(up)
            where.append((i, j) + k)
            up.append(len(up))
    sets = [[[frozenset(np.nonzero(r[i, j] == k)[0]) for k in range(t[i, j] + 1)] for j in range(len(hs))] for r, t in zip(runs, top) for i in range(len(xs))]
    sets = [sets[len(xs) * s:len(xs) * (s + 1)] for s in range(n)]
    over = (xs * GRID >= X[0]) & (xs * GRID <= X[-1])
    clear = foot[over].all(0)                     # heights where the foot passes over the whole card
    above = [clear[w[1]] for w in where]
    links = []
    for w, a in number.items():
        for i, j in ((w[0] + 1, w[1]), (w[0], w[1] + 1)):
            if i < len(xs) and j < len(hs) and foot[i, j]:
                near = [[k for k in range(1, top[s][i, j] + 1) if sets[s][w[0]][w[1]][w[2 + s]] & sets[s][i][j][k]] for s in range(n)]
                links += [(a, number[(i, j) + k]) for k in itertools.product(*near)]
    for a, b in links:
        if above[a] and above[b]:
            up[find(a)] = find(b)
    home, far = 1, 1 + round(step / GRID)
    names = {}
    for a, w in enumerate(where):
        if above[a]:
            names.setdefault(find(a), set()).update("".join(c) for c in itertools.product(*[[str(v) for v, t in ((0, home), (1, far)) if t in sets[s][w[0]][w[1]][w[2 + s]]] for s in range(n)]))
    raised = {k: v for k, v in names.items() if v}
    assert sorted(map(sorted, raised.values())) == [["".join(c)] for c in itertools.product("01", repeat=n)], list(raised.values())
    found = []
    for e, x in enumerate(X):
        own = {}

        def get(a):
            own.setdefault(a, a)
            while own[a] != a:
                a = own[a]
            return a

        key = lambda a: find(a) if above[a] else a if abs(xs[where[a][0]] * GRID - x) < data["pitch"] / 2 else None
        for a, b in links:
            if above[a] and above[b]:
                continue
            p, q = key(a), key(b)
            if p is not None and q is not None:
                own[get(p)] = get(q)
        groups = {}
        for a in list(own):
            if a in raised:
                groups.setdefault(get(a), []).append(min(raised[a]))
        found.append(sorted(sorted(g) for g in groups.values() if len(g) > 1))
    want = [[sorted(w)] for w in data["want"]]
    assert found == want, (found, want)
    print(f"meshes: {len(where):,} cells of {GRID} mm, {len(raised)} positions with the bar up, {len(X)} holes join exactly the right two")


main()
