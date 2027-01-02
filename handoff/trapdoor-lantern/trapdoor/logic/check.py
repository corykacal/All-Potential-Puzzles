"""Independent checker for Trapdoor layouts. Shares no code with trapdoor.js.

python3 check.py layout.json ...      check files
python3 check.py --sweep 60 [level]   generate seeds 1..60 at each level and check all
python3 check.py --continuum file     round pin, free simultaneous motion, fine 4D grid
"""
import heapq, itertools, json, math, pathlib, subprocess, sys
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


# ---------------------------------------------------------------- loose parts
# The four plates as bare shapes on a table. Pitch 1, marble axis at the origin,
# x east, y south, each plate drawn at the middle of its travel. A plate in a bay
# is its shape moved along that bay. Nothing below knows the h/v formulas.
AX = AY = 10.0


def parts(y):
    n, mid = y["n"], (y["n"] - 1) / 2
    out = {}
    for i, side in ((0, -1), (1, 1)):
        cells, links = set(), set()
        for j, across in ((0, -1), (1, 1)):
            for e in y["mazes"][f"h{i}v{j}"]["edges"]:
                a, b = [(across * AX + c - mid, side * AY + r - mid) for c, r in e]
                cells |= {a, b}
                links.add(frozenset((a, b)))
        pocket = {(across * AX + (n - 1 - y["home"][i]) - mid, side * AY + y["home"][2 + j] - mid)
                  for j, across in ((0, -1), (1, 1))}
        out[f"h{i}"] = dict(cells=cells, links=links, bite=(mid - y["home"][i], 0.0), pocket=pocket,
                            body=(-20, 20, *sorted((side * .1, side * 20))), knob=(0, side * 20))
    for j, across in ((0, -1), (1, 1)):
        out[f"v{j}"] = dict(pins={(across * AX, -AY), (across * AX, AY)}, bite=(0.0, mid - y["home"][2 + j]),
                            body=(*sorted((across * .1, across * 20)), -20, 20), knob=(across * 20, 0))
    return out


def spun(p):
    """The same part turned half round on the table."""
    t = lambda q: (-q[0] + 0.0, -q[1] + 0.0)
    o = dict(p, bite=t(p["bite"]), knob=t(p["knob"]))
    x0, x1, y0, y1 = p["body"]
    o["body"] = (-x1, -x0, -y1, -y0)
    for k in ("cells", "pins", "pocket"):
        if k in p:
            o[k] = {t(q) for q in p[k]}
    if "links" in p:
        o["links"] = {frozenset(t(q) for q in e) for e in p["links"]}
    return o


def fits(y):
    """Every way to lay two h plates and two v plates in the two decks. Each knob must
    reach one of the two rails of its deck and the two plates must not overlap."""
    P = parts(y)
    def deck(a, b):
        for s, t in itertools.product((0, 1), repeat=2):
            A, B = spun(P[a]) if s else P[a], spun(P[b]) if t else P[b]
            (p0, p1, q0, q1), (r0, r1, s0, s1) = A["body"], B["body"]
            if min(p1, r1) > max(p0, r0) and min(q1, s1) > max(q0, s0):
                continue
            yield (a + "'" * s, b + "'" * t), (A, B)
    return [(x + z, H + V) for x, H in deck("h0", "h1") for z, V in deck("v0", "v1")]


def play(n, four):
    """States, moves and wins of four plates lying in the bays, from shapes alone.
    State: east shift of the north and south plate, south shift of the west and east one."""
    north, south = sorted(four[:2], key=lambda p: p["knob"][1])
    west, east = sorted(four[2:], key=lambda p: p["knob"][0])
    mid = (n - 1) / 2
    spots = [(h, p, k) for h, H in ((0, north), (1, south)) for k, V in ((2, west), (3, east))
             for p in V["pins"] if p[1] * H["knob"][1] > 0]
    assert len(spots) == 4
    plates = (north, south)
    at = lambda s, h, p, k: (p[0] - (s[h] - mid), p[1] + (s[k] - mid))
    legal = lambda s: all(at(s, h, p, k) in plates[h]["cells"] for h, p, k in spots)
    def step(s, t):
        for h, p, k in spots:
            a, b = at(s, h, p, k), at(t, h, p, k)
            if a != b and frozenset((a, b)) not in plates[h]["links"]:
                return False
        return True
    S = [s for s in itertools.product(range(n), repeat=4) if legal(s)]
    G = {s: [t for k in range(4) for d in (-1, 1) for t in [nudge(s, k, d)]
             if 0 <= t[k] < n and step(s, t)] for s in S}
    wins = [s for s in S if all(abs(north["bite"][0] + s[0] - mid) + abs(south["bite"][0] + s[1] - mid) +
                                abs(west["bite"][1] + s[2] - mid) + abs(east["bite"][1] + s[3] - mid) < 1e-9 for _ in (0,))]
    full = [s for s in S if all(at(s, h, p, k) in plates[h]["pocket"] for h, p, k in spots)]
    out = (0, n - 1, n - 1, 0)            # each knob pulled as far out as its own hand sees it
    return G, wins, full, out


def assemblies(y):
    """Solve the puzzle as built from each fitting assembly. All must be the same game."""
    n, base, rows = y["n"], None, []
    for names, four in fits(y):
        G, wins, full, out = play(n, four)
        assert len(wins) == 1, f"{names}: {len(wins)} winning positions"
        assert wins == full, f"{names}: pockets and trapdoor disagree"
        S, C = slides(G, out), clicks(G, out)
        rows.append((names, S.get(wins[0]), C.get(wins[0]), len(C), len(G)))
        half = lambda s: (n - 1 - s[1], n - 1 - s[0], n - 1 - s[3], n - 1 - s[2])
        game = {frozenset((s, t)) for s in G for t in G[s]}
        turned = {frozenset((half(s), half(t))) for s in G for t in G[s]}
        if base is None:
            base = (game, wins[0])
        same = (game, wins[0]) == base or (turned, half(wins[0])) == base
        assert same, f"{names}: a different puzzle"
    assert len(rows) == 4 and len({r[1:] for r in rows}) == 1, rows
    return rows


# ---------------------------------------------------------------- wall strength
def lever(n, E):
    """Longest arm, in cells, between a pin's push on a wall and a wall section that has
    to carry it. Best support wins (least worst arm over all routes to solid plate)."""
    cells = set().union(*E)
    everywhere = {(c, r) for c in range(n) for r in range(n)}
    block, held = {}, set()
    for c, r in everywhere - cells:
        for v in itertools.product((c, c + 1), (r, r + 1)):
            block.setdefault(v, set()).update(itertools.product((c, c + 1), (r, r + 1)))
    corners = {(x, y) for x in range(n + 1) for y in range(n + 1)}
    rim = {v for v in corners if v[0] in (0, n) or v[1] in (0, n)}
    thin, touch = {}, []
    for c, r in everywhere:
        for d in ((1, 0), (0, 1)):
            o = (c + d[0], r + d[1])
            if o not in everywhere or frozenset(((c, r), o)) in E or not {(c, r), o} & cells:
                continue
            ends = ((c + d[0], r + d[1]), (c + 1, r + 1))
            axis = 1 if d == (1, 0) else 0           # the wall runs along this axis
            touch.append((ends, axis, {(c, r), o} <= cells))
            if {(c, r), o} <= cells:
                thin.setdefault(ends[0], []).append(ends[1])
                thin.setdefault(ends[1], []).append(ends[0])
    worst = []
    for ends, axis, is_thin in touch:
        at = (ends[0][axis] + ends[1][axis]) / 2
        q, seen = [(.5 if is_thin else 0., v) for v in ends], set()
        heapq.heapify(q)
        while q:
            a, v = heapq.heappop(q)
            if v in seen:
                continue
            seen.add(v)
            if v in rim:
                worst.append(a)
                break
            for w in block.get(v, ()):
                heapq.heappush(q, (a, w))
            for w in thin.get(v, ()):
                heapq.heappush(q, (max(a, abs(v[axis] - at), abs(w[axis] - at)), w))
        else:
            raise AssertionError("loose wall")
    return worst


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
        assert sum(pin(n, b, *q) in e for e in E) == 1, "home is not a pocket"
    G = graph(n, M)
    C, S = clicks(G, a), slides(G, a)
    assert clicks(G, b).keys() == C.keys(), "some reachable state cannot get home"
    sol, st = y["solution"], y["stats"]
    assert (S[b], C[b]) == (sol["slides"], sol["clicks"]), (S[b], C[b])
    assert st["reachable"] == len(C)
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
    assert rest == list(st["slides_without_maze"].values())
    assert all(a[k] in (0, n - 1) for k in range(4)) and all(0 < x < n - 1 for x in b)
    assert b[2] + b[3] == n - 1, "pin plates differ"
    arms = [lever(n, M[q]) for q in QUAD]
    assert [max(x) for x in arms] == st["longest_wall_lever"], ([max(x) for x in arms], st["longest_wall_lever"])
    rows = assemblies(y)
    assert rows[0][1:4] == (S[b], C[b], len(C))
    lost = rows[0][4] - len(C)
    assert lost == st["stranded"]
    return dict(slides=S[b], clicks=C[b], states=len(C), rest=rest, arm=max(map(max, arms)),
                arms=[x for z in arms for x in z], lost=lost, fits=len(rows))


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


def sweep(count, levels, engine):
    previous = 0
    for level in levels:
        js = ("const T=require(process.argv[1]),o=[];for(let s=1;s<=+process.argv[2];s++){const t=Date.now();"
              "const y=T.generate(s,+process.argv[3]);o.push([y,Date.now()-t])}console.log(JSON.stringify(o))")
        run = lambda k: json.loads(subprocess.check_output(["node", "-e", js, str(engine), str(k), str(level)]))
        made = run(count)
        assert [y for y, _ in run(3)] == [y for y, _ in made[:3]], "not repeatable"
        facts = [check(y) for y, _ in made]
        one, four, arms, every = Counter(), Counter(), Counter(f["arm"] for f in facts), Counter()
        for (y, _), f in zip(made, facts):
            a, b = looks(y)
            one.update(a); four[b] += 1; every.update(f["arms"])
        sl = [f["slides"] for f in facts]
        span = lambda k: f"{min(f[k] for f in facts)}-{max(f[k] for f in facts)}"
        assert min(sl) > previous, "levels overlap"
        previous = max(sl)
        total = sum(every.values())
        print(f"level {level}: {count} pass; slides {span('slides')}, clicks {span('clicks')}, states {span('states')}, "
              f"worst share left after opening one maze {max(max(f['rest']) / f['slides'] for f in facts):.2f}\n"
              f"  fitting assemblies {sum(f['fits'] for f in facts)}, all the same puzzle; drop-in positions that cannot be solved: "
              f"{sum(f['lost'] for f in facts)} in {sum(f['lost'] > 0 for f in facts)} puzzles\n"
              f"  longest wall lever per puzzle {dict(sorted(arms.items()))}, every wall a pin can push "
              f"{ {k: f'{v / total:.0%}' for k, v in sorted(every.items())} }\n"
              f"  distinct boards {len(four)}, distinct mazes {len(one)}/{4 * count} (commonest x{max(one.values())}), "
              f"slowest {max(t for _, t in made)} ms, seeds missing a soft target {sum(y['recipe']['misses'] > 0 for y, _ in made)}", flush=True)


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
    args = sys.argv[1:]
    engine = HERE / "trapdoor.js"
    if "--engine" in args:
        k = args.index("--engine"); engine = pathlib.Path(args[k + 1]).resolve(); del args[k:k + 2]
    if args[0] == "--sweep":
        sweep(int(args[1]), [int(args[2])] if len(args) > 2 else range(4), engine)
    elif args[0] == "--continuum":
        for name in args[1:]:
            y = json.load(open(name))
            assert continuum(y, 8, 2, .35, 16) == 0
            assert continuum(y, 8, 2, 1.2, 8) == 0
            assert continuum(y, 8, 1, 2.6, 8) == 0
            print("  control, walls gone:", end=" ")
            assert continuum(y, 8, .5, 4.1, 8) > 0
    else:
        for name in args:
            f = check(json.load(open(name)))
            print(name, {k: v for k, v in f.items() if k != "arms"})
