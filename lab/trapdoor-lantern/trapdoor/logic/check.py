"""Independent checker for Trapdoor layouts. Shares no code with trapdoor.js.

python3 check.py layout.json ...      check files
python3 check.py --sweep 60           generate seeds 1..60 at each level and check all
python3 check.py --continuum file     round pin, free simultaneous motion, fine 4D grid
"""
import itertools, json, math, pathlib, subprocess, sys
from collections import deque, Counter
HERE = pathlib.Path(__file__).resolve().parent
QUAD = [(i, j) for i in (0, 1) for j in (0, 1)]


def slots(y):
    return {(i, j): {frozenset(map(tuple, e)) for e in y["mazes"][f"h{i}v{j}"]["edges"]}
            for i, j in QUAD}


def pin(n, s, i, j):
    return (n - 1 - s[i], s[2 + j])


def step_ok(n, M, s, t):
    """Every pin that changed cell must have crossed an open slot."""
    if not all(0 <= x < n for x in t):
        return False
    return all(pin(n, s, *q) == pin(n, t, *q) or frozenset((pin(n, s, *q), pin(n, t, *q))) in M[q]
               for q in QUAD)


def nudge(s, k, d):
    return s[:k] + (s[k] + d,) + s[k + 1:]


def graph(n, M):
    G = {}
    for s in itertools.product(range(n), repeat=4):
        G[s] = [t for k in range(4) for d in (-1, 1) for t in [nudge(s, k, d)] if step_ok(n, M, s, t)]
    return G


def clicks(G, a):
    D, q = {a: 0}, deque([a])
    while q:
        s = q.popleft()
        for t in G[s]:
            if t not in D:
                D[t] = D[s] + 1
                q.append(t)
    return D


def slides(G, a):
    """0-1 search on (state, moving plate): changing plate costs one, going on is free."""
    D, q, best = {}, deque([(0, a, None)]), {}
    while q:
        c, s, k = q.popleft()
        if D.get((s, k), 10**9) <= c:
            continue
        D[s, k] = c
        best[s] = min(best.get(s, c), c)
        for t in G[s]:
            j = next(i for i in range(4) if s[i] != t[i])
            if j == k:
                q.appendleft((c, t, j))
            else:
                q.append((c + 1, t, j))
    return best


def check(y):
    n, M, a, b = y["n"], slots(y), tuple(y["start"]), tuple(y["home"])
    for q, E in M.items():
        cells = set().union(*E)
        for e in E:
            (c, r), (c2, r2) = e
            assert abs(c - c2) + abs(r - r2) == 1 and all(0 <= z < n for z in (c, r, c2, r2))
        seen, todo = set(), [next(iter(cells))]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo += [v for e in E if u in e for v in e if v != u]
        assert seen == cells, "slot in several pieces"
        assert len(E) == len(cells) - 1, "slot loop would cut out an island"
        assert pin(n, a, *q) in cells and pin(n, b, *q) in cells
    G = graph(n, M)
    C, S = clicks(G, a), slides(G, a)
    assert clicks(G, b).keys() == C.keys(), "some reachable state cannot get home"
    sol = y["solution"]
    assert (S[b], C[b]) == (sol["slides"], sol["clicks"]), (S[b], C[b])
    assert y["stats"]["reachable"] == len(C)
    s, last = a, None
    assert tuple(sol["states"][0]) == a and len(sol["moves"]) == S[b]
    for (name, d), want in zip(sol["moves"], sol["states"][1:]):
        k = ["h0", "h1", "v0", "v1"].index(name)
        assert name != last and d
        last = name
        for _ in range(abs(d)):
            t = nudge(s, k, 1 if d > 0 else -1)
            assert step_ok(n, M, s, t)
            s = t
        assert s == tuple(want)
    assert s == b
    used = {q: set() for q in QUAD}
    for s in C:
        for t in G[s]:
            for q in QUAD:
                if pin(n, s, *q) != pin(n, t, *q):
                    used[q].add(frozenset((pin(n, s, *q), pin(n, t, *q))))
    assert used == M, "a visible slot can never be travelled"
    grid = {frozenset(((c, r), (c + x, r + 1 - x))) for c in range(n) for r in range(n) for x in (0, 1)
            if c + x < n and r + 1 - x < n}
    rest = [slides(graph(n, {**M, q: grid}), a)[b] for q in QUAD]
    assert rest == list(y["stats"]["slides_without_maze"].values())
    assert all(a[k] in (0, n - 1) for k in range(4)) and all(0 < x < n - 1 for x in b)
    return S[b], C[b], len(C), rest


def looks(y):
    """Mazes up to turning and mirroring, alone and as the whole four-maze picture."""
    n = y["n"]
    def turn(p, g, m):
        c, r = p
        if g & 4: c, r = r, c
        return (m - c if g & 1 else c, m - r if g & 2 else r)
    def form(E, m):
        return min(tuple(sorted(tuple(sorted(turn(p, g, m) for p in e)) for e in E)) for g in range(8))
    M = slots(y)
    whole = [[(c + n * j, r + n * i) for c, r in e] for (i, j), E in M.items() for e in E]
    return [form(E, n - 1) for E in M.values()], form(whole, 2 * n - 1)


def sweep(count):
    previous = 0
    for level in range(4):
        js = ("const T=require(process.argv[1]),o=[];for(let s=1;s<=+process.argv[2];s++){const t=Date.now();"
              "const y=T.generate(s,+process.argv[3]);o.push([y,Date.now()-t])}console.log(JSON.stringify(o))")
        run = lambda k: json.loads(subprocess.check_output(["node", "-e", js, str(HERE / "trapdoor.js"), str(k), str(level)]))
        made = run(count)
        assert [y for y, _ in run(5)] == [y for y, _ in made[:5]], "not repeatable"
        facts = [check(y) for y, _ in made]
        one, four = Counter(), Counter()
        for y, _ in made:
            a, b = looks(y)
            one.update(a); four[b] += 1
        sl = [f[0] for f in facts]
        assert min(sl) > previous, "levels overlap"
        previous = max(sl)
        print(f"level {level}: {count} pass; slides {min(sl)}-{max(sl)}, clicks {min(f[1] for f in facts)}-{max(f[1] for f in facts)}, "
              f"states {min(f[2] for f in facts)}-{max(f[2] for f in facts)}, worst slides left after opening one maze "
              f"{max(max(f[3]) / f[0] for f in facts):.2f}, distinct boards {len(four)}, distinct mazes {len(one)}/{4 * count} "
              f"(commonest x{max(one.values())}), slowest {max(t for _, t in made)} ms, "
              f"seeds missing a soft target {sum(y['recipe']['misses'] > 0 for y, _ in made)}")


def continuum(y, pitch, radius, gap, div):
    """Pin centres anywhere, all plates moving at once. Counts station changes on the
    cheapest path: nearest-station changes cost one each, everything else is free.
    Diagonal hops between legal samples are allowed unchecked, which favours shortcuts."""
    import numpy as np, shapely
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import dijkstra
    n, N = y["n"], (y["n"] - 1) * div + 1
    w = radius + gap
    ax = np.arange(N) * pitch / div
    ok = {}
    for q, E in slots(y).items():
        slot = shapely.union_all([shapely.box(min(a[0], b[0]) * pitch - w, min(a[1], b[1]) * pitch - w,
              max(a[0], b[0]) * pitch + w, max(a[1], b[1]) * pitch + w) for a, b in map(tuple, E)])
        X, V = np.meshgrid(ax[::-1], ax, indexing="ij")
        P = shapely.points(X, V)
        ok[q] = shapely.contains(slot, P) & (shapely.distance(slot.boundary, P) >= radius - 1e-9)
    F = (ok[0, 0][:, None, :, None] & ok[0, 1][:, None, None, :] & ok[1, 0][None, :, :, None] & ok[1, 1][None, :, None, :])
    ids = np.full(F.shape, -1); pts = np.argwhere(F); ids[F] = np.arange(len(pts))
    near = (pts + div // 2) // div
    I, J, W = [], [], []
    padded = np.pad(ids, 1, constant_values=-1)
    for d in itertools.product((-1, 0, 1), repeat=4):
        if d <= (0, 0, 0, 0): continue
        j = padded[tuple((pts + 1 + np.array(d)).T)]
        i = np.flatnonzero(j >= 0); j = j[i]
        I.append(i); J.append(j); W.append(np.abs(near[i] - near[j]).sum(1) + 1e-7)
    A = coo_matrix((np.concatenate(W), (np.concatenate(I), np.concatenate(J))), shape=(len(pts),) * 2).tocsr()
    D = dijkstra(A, directed=False, indices=ids[tuple(np.array(y["start"]) * div)])
    C = clicks(graph(n, slots(y)), tuple(y["start"]))
    bad = extra = 0
    for s in itertools.product(range(n), repeat=4):
        k = ids[tuple(np.array(s) * div)]
        got = D[k] if k >= 0 else math.inf
        if s in C: bad += round(got) != C[s]
        else: extra += got < math.inf
    home = D[ids[tuple(np.array(y["home"]) * div)]]
    play = gap + (1 - 1 / math.sqrt(2)) * radius
    print(f"pitch {pitch} pin {2 * radius} slot {2 * w:g}: gap+0.293r = {play:.2f} vs pitch/2 = {pitch / 2}; {len(pts)} poses; "
          f"home {home:.0f} clicks (grid {C[tuple(y['home'])]}), states with a shortcut {bad}, newly reachable {extra}")
    return bad + extra


if __name__ == "__main__":
    if sys.argv[1] == "--sweep":
        sweep(int(sys.argv[2]))
    elif sys.argv[1] == "--continuum":
        for name in sys.argv[2:]:
            y = json.load(open(name))
            assert continuum(y, 8, 2, .35, 16) == 0
            assert continuum(y, 8, 2, 1.2, 8) == 0
            assert continuum(y, 8, 1, 2.6, 8) == 0
            print("  control, walls gone:", end=" ")
            assert continuum(y, 8, .5, 4.1, 8) > 0
    else:
        for name in sys.argv[1:]:
            print(name, *check(json.load(open(name))))
