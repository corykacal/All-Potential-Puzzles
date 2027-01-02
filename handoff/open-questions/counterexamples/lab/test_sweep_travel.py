"""Independent searches against written claims in research/travel, research/tilt and research/tracks.

Each function rebuilds one game from the rules in its note and compares exact
results with the stated formula. Nothing here imports another checker. A pass
covers only the finite ranges printed, and never the general statement.
Run from the repository root with: python3 -B lab/test_sweep_travel.py
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import asin, gcd, prod, sqrt
import random

INF = 10**9


# ---------------------------------------------------------------- tracks
def expand(turns, height):
    walk = [0]
    for x in list(turns) + [height]:
        while walk[-1] != x:
            walk.append(walk[-1] + (1 if x > walk[-1] else -1))
    return walk


def neighbours(walks, s):
    for step in (1, -1):
        options = []
        for w, i in zip(walks, s):
            options.append([j for j in (i - 1, i + 1) if 0 <= j < len(w) and w[j] == w[i] + step])
        yield from product(*options)


def escape(walks):
    start, goal = (0,) * len(walks), tuple(len(w) - 1 for w in walks)
    seen, layer, d = {start}, [start], 0
    while layer:
        if goal in layer:
            return d
        fresh = []
        for s in layer:
            for t in neighbours(walks, s):
                if t not in seen:
                    seen.add(t)
                    fresh.append(t)
        layer, d = fresh, d + 1
    return None


def turn_lists(height, bends):
    out = [()]
    for k in range(bends):
        out = [t + (x,) for t in out for x in range(1, height)
               if (x > (t[-1] if t else 0) if k % 2 == 0 else x < t[-1])]
    return out


def worst_escape():
    """height_bounds.md: the longest shortest escape at height H with at most M bends in all."""
    @lru_cache(None)
    def claim(h, m):
        if h <= 2:
            return h
        return max(2 + (1 + x) * claim(h - 2, m - x) for x in range(0, m + 1, 2))

    def splits(left, top):
        if left == 0:
            yield ()
        for b in range(min(left, top), 1, -2):
            for rest in splits(left - b, b):
                yield (b,) + rest

    total = 0
    for height, bends in ((3, 4), (4, 4), (5, 2), (5, 4), (6, 4), (7, 2)):
        words = {b: turn_lists(height, b) for b in range(2, bends + 1, 2)}
        best = 0
        for shape in splits(bends, bends):
            for family in product(*(words[b] for b in shape)):
                if any(shape[i] == shape[i + 1] and family[i] > family[i + 1] for i in range(len(shape) - 1)):
                    continue
                best = max(best, escape([expand(t, height) for t in family]))
                total += 1
        assert best == claim(height, bends), (height, bends, best, claim(height, bends))
    print(f"worst escape: {total} families of tracks, maximum equals the recurrence")


def census():
    """track_census.md, first row: height 5, at most four turns, three tracks."""
    words = [()] + [t for b in (2, 4) for t in turn_lists(5, b)]
    walks = [expand(t, 5) for t in words if t]
    pair = {c: escape([walks[i] for i in c]) for c in combinations(range(len(walks)), 2)}
    far, gaps = Counter(), Counter()
    for c in combinations(range(len(walks)), 3):
        d = escape([walks[i] for i in c])
        far[d] += 1
        gaps[d - max(pair[c[:k] + c[k + 1:]] for k in range(3))] += 1
    got = (len(walks), sum(far.values()), sum(far.values()) - gaps[0], max(far), far[max(far)], max(gaps), gaps[max(gaps)])
    assert got == (37, 7770, 5661, 45, 3, 8, 116), got
    print("track census: first row reproduced", got)


def crescent_missions():
    """interaction_search.md and crescent.md: exact lengths and numbers of shortest walks."""
    walks = [expand(t, 5) for t in ((4, 1, 4, 1, 4, 3), (3, 2, 3, 2, 3, 2), (3, 1, 4, 1, 3, 1))]
    start, goal = (0, 0, 0), tuple(len(w) - 1 for w in walks)
    near = {}
    queue = [start]
    while queue:
        s = queue.pop()
        if s not in near:
            near[s] = list(neighbours(walks, s))
            queue += near[s]
    assert (len(near), sum(map(len, near.values())) // 2) == (265, 303)

    def bits(track, marks):
        b = [0]
        for k in range(len(walks[track]) - 1):
            b.append(b[-1] ^ (k in marks))
        return b

    def shortest(first, second, light, clear):
        """Keep the whole reduced word, so no winding argument is used."""
        layer, seen, d = {(start, (), light is None): 1}, set(), 0
        while layer:
            done = sum(c for (s, w, f), c in layer.items() if s == goal and f and not (clear and w))
            if done:
                return d, done
            seen |= set(layer)
            fresh = defaultdict(int)
            for (s, w, f), c in layer.items():
                if s == goal:
                    continue
                for t in near[s]:
                    word = w
                    if clear:
                        for letter, (track, b) in ((1, first), (2, second)):
                            move = b[t[track]] - b[s[track]]
                            if move:
                                z = letter * move
                                word = word[:-1] if word and word[-1] == -z else word + (z,)
                    key = (t, word, f or t == light)
                    if key not in seen:
                        fresh[key] += c
            layer, d = fresh, d + 1

    lit = (11, 9, 3)
    main = ((2, bits(2, {6, 9})), (0, bits(0, {4, 7, 9, 13})))
    assert [shortest(*main, x, y) for x, y in ((None, False), (None, True), (lit, False), (lit, True))] == \
        [(57, 6), (75, 1), (91, 512), (135, 2304)]
    rows = (((0, {0, 13}), (2, {3, 18}), lit, 83, 95), ((0, {9, 15}), (2, {1, 10}), lit, 57, 109),
            ((0, {4, 15}), (2, {1, 10}), lit, 75, 117), ((0, {0, 2, 5, 11}), (2, {5, 7, 15, 17}), (9, 3, 17), 57, 87))
    for (a, p), (b, q), light, word, both in rows:
        pair = ((a, bits(a, p)), (b, bits(b, q)))
        assert (shortest(*pair, None, True)[0], shortest(*pair, light, True)[0]) == (word, both)
    print("three tracks: 57/6, 75/1, 91/512, 135/2304 and four more mark tables reproduced")


# ---------------------------------------------------------------- travel
def night_line():
    """night_count.md: length and number of shortest scripts."""
    def legal(s, k):
        if s.count(1) > k or any(s[i] == 1 and s[i - 1] != 2 for i in range(1, len(s))):
            return False
        run, seen = 0, False
        for i, v in enumerate(s):
            if v == 2:
                if i + 1 < len(s) and s[i + 1] == 1:
                    run += 1
                else:
                    if seen and run % 2:
                        return False
                    seen, run = True, 0
        return not (seen and run % 2)

    def search(n, k):
        start, goal = (0,) * n, (0,) * (n - 1) + (2,)
        seen, layer, d = {start}, {start: 1}, 0
        while goal not in layer:
            fresh = defaultdict(int)
            for s, c in layer.items():
                for i in range(n):
                    for v in (s[i] - 1, s[i] + 1):
                        if 0 <= v <= 2:
                            t = s[:i] + (v,) + s[i + 1:]
                            if t not in seen and legal(t, k):
                                fresh[t] += c
            seen |= set(fresh)
            layer, d = fresh, d + 1
        return d, layer[goal]

    def plans(k, r):
        row = [1] * (min(r, 2 * k) + 1)
        for l in range(1, k):
            top = min(r, 2 * (k - l))
            if l % 2 == 0:
                row = [sum(row[j:top + 1]) for j in range(top + 1)]
            else:
                row = [row[j] + (row[1] if j == 0 and r else 0) for j in range(top + 1)]
        return row[0]

    for k in range(1, 5):
        count, length, gain = [1] * (2 * k + 1), [0], [0]
        for n in range(1, 9):
            saved = sum(gain[j] for j in range(n - 2, 0, -2)[:k - 1]) if n > 2 else 0
            length.append(2 * (1 + length[-1] - saved))
            gain.append(length[n] - length[n - 1] - 1)
            if n > 2 * k:
                r = n - 2 * k
                count.append(count[n - 1] * (plans(k, r) * plans(k, r - 1) * count[r])**2)
            assert search(n, k) == (length[n], count[n]), (n, k)
    print("Night Line: lengths and counts match both recurrences for 1..8 rows and 1..4 washers")


def claw_rings():
    """claw_ring.md: a solvable ring of K claws needs at most K-2 reversals, nested rings exactly that."""
    def reversals(size, opens, closes, start, held):
        """Least reversals from one state to all claws open, minimized over stops."""
        full = (1 << len(opens)) - 1
        on, off = [0] * size, [0] * size
        for j, (a, b) in enumerate(zip(opens, closes)):
            on[a] |= 1 << j
            off[b] |= 1 << j
        cost = {(start, held, d): 0 for d in (1, -1)}
        queue = deque(cost)
        while queue:
            p, s, d = queue.popleft()
            c = cost[p, s, d]
            if s == full:
                return c
            tooth = p if d == 1 else (p - 1) % size
            t = ((p + d) % size, (s | on[tooth]) & ~off[tooth], d)
            if cost.get(t, INF) > c:
                cost[t] = c
                queue.appendleft(t)
            if cost.get((p, s, -d), INF) > c + 1:
                cost[p, s, -d] = c + 1
                queue.append((p, s, -d))
        return INF

    rng, rings, worst = random.Random(5), 0, Counter()
    for claws in (2, 3, 4, 5):
        for _ in range(600):
            size = rng.randint(2, 2 * claws)
            pairs = [rng.sample(range(size), 2) for _ in range(claws)]
            opens, closes = zip(*pairs)
            need = max(reversals(size, opens, closes, rng.randrange(size), rng.randrange(1 << claws)) for _ in range(6))
            rings += 1
            if need < INF:
                assert need <= claws - 2, pairs
                worst[claws] = max(worst[claws], need)
    for claws in range(2, 9):
        line = [("l", j) for j in range(claws, 0, -1)] + [("r", j) for j in range(1, claws + 1)]
        spot = {x: i for i, x in enumerate(line)}
        opens = [spot["l" if j % 2 else "r", j] for j in range(1, claws + 1)]
        closes = [spot["r" if j % 2 else "l", j] for j in range(1, claws + 1)]
        best = min(reversals(2 * claws, opens, closes, p, 0) for p in range(2 * claws))
        assert best == claws - 2, (claws, best)
    print(f"claw rings: {rings} random rings obey the bound K-2, nested rings with 2..8 claws attain it")


def three_clocks():
    """three_clocks.md: sharp gap and the exact set of shortened lengths for coprime odd sizes."""
    length = lambda t: 2 * t - 1 if t > 0 else -2 * t
    cases = 0
    for k, top in ((2, 24), (3, 16)):
        for sizes in combinations(range(3, top, 2), k):
            whole = prod(sizes)
            if any(gcd(a, b) > 1 for a, b in combinations(sizes, 2)) or whole > 3000:
                continue
            rest = [whole // n for n in sizes]
            gaps, most = defaultdict(int), 0
            for t in range(-(whole - 1) // 2, (whole - 1) // 2 + 1):
                short = max(length((t + (m - 1) // 2) % m - (m - 1) // 2) for m in rest)
                most = max(most, length(t) - short)
                if length(t) - short == whole - max(rest):
                    gaps[short] += 1
            assert most == whole - max(rest)
            if max(sizes) < 2 * min(sizes):
                low = (max(rest) - min(rest)) // 2
                assert sorted(gaps) == list(range(low, max(rest))) and set(gaps.values()) == {1}, sizes
            cases += 1
    print(f"three clocks: sharp gap and its exact set of lengths hold for {cases} size lists")


def cap_saving():
    """price_limits.md: the largest saving in the cap over all graphs and integer station prices."""
    def first_bad(n, rows, cost):
        """Least charge of a first-hit walk that uses at least one row backward."""
        dist = {(0, 0): 0}
        for _ in range(2 * n * n):
            changed = False
            for (v, f), d in list(dist.items()):
                if v == n - 1:
                    continue
                for (a, b, _), c in zip(rows, cost):
                    for x, y, g in ((a, b, f), (b, a, 1)):
                        if x == v and d + c < dist.get((y, g), INF):
                            dist[y, g] = d + c
                            changed = True
            if not changed:
                break
        return dist.get((n - 1, 1), INF)

    boards = 0
    for n, limit in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)):
        pairs, best = list(combinations(range(n), 2)), 0
        for weights in product([None, *range(limit + 1)], repeat=len(pairs)):
            rows = [(a, b, w) for (a, b), w in zip(pairs, weights) if w is not None]
            ahead, back = [0] + [INF] * (n - 1), [INF] * (n - 1) + [0]
            for a, b, w in rows:
                ahead[b] = min(ahead[b], ahead[a] + w)
            for a, b, w in reversed(rows):
                back[a] = min(back[a], back[b] + w)
            if ahead[-1] > limit or max(ahead + back) >= INF:
                continue
            boards += 1
            level = [0] + [-INF] * (n - 1)
            for a, b, w in rows:
                level[b] = max(level[b], level[a] + (limit - w) // 2 + 1)
            cap = None
            for end in range(1 - limit, level[-1] + 1):
                for inner in product(range(-n * limit - 1, limit + level[-1] + 2), repeat=n - 2):
                    p = (0, *inner, end)
                    cost = [w + p[b] - p[a] for a, b, w in rows]
                    if min(cost) > 0 and first_bad(n, rows, cost) - end > limit:
                        cap = end
                        break
                if cap is not None:
                    break
            best = max(best, level[-1] - cap)
        half, steps = limit // 2, n - 1
        claim = half * steps + (steps - 1 + limit) // 2 if limit % 2 == 0 else (half + 1) * steps + half
        assert best == claim, (n, limit, best, claim)
    print(f"cap saving: exhaustive over {boards} priced graphs on two or three stations, limits up to 3")


def combs():
    """adaptive_reader.md: capacity of a translated comb and the equality game."""
    def capacity(gaps, presses):
        out = [1]
        for _ in range(presses):
            best = run = 0
            for g in gaps:
                run = run + g if g <= out[-1] else 0
                best = max(best, run)
            out.append(2 * out[-1] + best)
        return out

    def moves(teeth, lo, hi):
        for s in range(lo + 1 - teeth[-1], hi):
            cuts = sorted({s + o for o in teeth if lo < s + o < hi})
            if cuts:
                ends = [lo, *cuts, hi]
                yield list(zip(ends, ends[1:]))

    checked = games = 0
    for size in range(1, 5):
        for gaps in product(range(1, 6), repeat=size - 1):
            teeth = [0]
            for g in gaps:
                teeth.append(teeth[-1] + g)
            claim = capacity(gaps, 6)

            @lru_cache(None)
            def read(lo, hi):
                return 0 if hi - lo == 1 else 1 + min(max(read(a, b) for a, b in m) for m in moves(teeth, lo, hi))

            if sum(gaps) <= 8:
                for t in (1, 2, 3):
                    assert read(0, claim[t]) == t < read(0, claim[t] + 1), (gaps, t)
                checked += 1
            if size > 3 or max(gaps, default=0) > 4:
                continue
            for settings in range(3, 11):
                @lru_cache(None)
                def second(lo, hi, x):
                    if x < lo or x >= hi or hi - lo == 1:
                        return 0
                    return 1 + min(max(second(a, b, x) for a, b in m) for m in moves(teeth, lo, hi))

                @lru_cache(None)
                def first(lo, hi):
                    if hi - lo == 1:
                        return second(0, settings, lo)
                    return 1 + min(max(first(a, b) for a, b in m) for m in moves(teeth, lo, hi))

                least = next(t for t in range(7) if claim[t] >= settings)
                assert first(0, settings) == least + (1 if 1 in gaps else 2), (gaps, settings)
                games += 1
    table = {g: capacity(g, 3)[3] for g in product(range(1, 25), repeat=3)}
    top = max(table.values())
    assert (top, min(sum(g) for g in table if table[g] == top), max(table[p, p, p] for p in range(1, 25))) == (34, 6, 29)
    print(f"combs: {checked} gap lists and {games} equality games match, four contacts give 34 with span 6 against 29")


def marked_dial():
    """reader_bound.md: fixed reading plan on a dial with five marks."""
    def spare(q):
        e = (q + 1) // 4
        return max(q - 1 + (q - 1) // 2 + (2 * q - 1) // 3, q - 1 + q // 2 + e + (q - e) // 2)

    for n in range(15, 22):
        best = n
        for rest in combinations(range(1, n), 4):
            marks = {0, *rest}
            while best > 2:
                half = (best - 1) // 2
                views = {tuple((x + e * t) % n in marks for t in range(half + 1)) for x in range(n) for e in (1, -1)}
                if len(views) < 2 * n:
                    break
                best = 2 * half
        q = 8
        while spare(q) < n:
            q += 1
        assert best == min(n, 2 * (q - 1)), (n, best)
    print("marked dial: best fixed plan over every placement of five marks matches the formula for 15..21 stops")


def lever_bank():
    """lever_prior.md: fewest levers and the number of smallest sets, six labels."""
    labels = range(1, 7)
    pairs = [frozenset(p) for p in combinations(labels, 2)]
    place = {p: i for i, p in enumerate(pairs)}
    read = lambda s: {tuple(map(int, x)) for x in s.split()}
    even = read("124 126 136 145 156 234 235 246 256 346 356 456")
    odd = read("124 126 135 146 156 234 236 245 256 346 356 456")
    every = set(combinations(labels, 3))
    pivot = {t for t in every if t == (1, 2, 3) or len({1, 2, 3} & set(t)) == 1}
    ladder = every - read("123 124 125 134 136 156 235 236 246 345")
    want = (("even", even, 9, 14), ("odd", odd, 8, 3), ("both", even | odd, 11, 99),
            ("pivot", pivot, 7, 3), ("ladder", ladder, 9, 48), ("all", every, 12, 10))
    for name, triples, least, number in want:
        best, count = INF, 0
        for r in range(7):
            for singles in combinations(labels, r):
                rules = [sum(1 << place[frozenset(t) - {i}] for i in t if i in singles) for t in triples]
                if 0 in rules:
                    continue
                for size in range(max(0, min(best, 13) - r) + 1):
                    hits = sum(all(m & x for x in rules) for m in (sum(1 << i for i in c) for c in combinations(range(15), size)))
                    if hits:
                        if r + size < best:
                            best, count = r + size, 0
                        count += hits
                        break
        assert (best, count) == (least, number), (name, best, count)
    print("lever bank: six minima and their numbers of smallest sets reproduced")


def rounding_formulas():
    """half_detent.md, signed_prior.md and residual_counts.md: closed formulas in exact arithmetic."""
    def offset(word, rho, parts):
        pose = lambda c, s: (s, 1 - s, s) if c == "A" else (s, s, 1 + s)
        dist = lambda p, q: rho * (abs(p[0] - q[0]) + abs(p[1] - q[1])) + abs(p[2] - q[2])
        spots, home = [F(i, parts) for i in range(parts + 1)], (F(0),) * 3
        value = {s: dist(home, pose(word[0], s)) for s in spots}
        for a, b in zip(word, word[1:]):
            value = {t: min(value[s] + dist(pose(a, s), pose(b, t)) for s in spots) for t in spots}
        return len(word) + 2 + min(value[s] + dist(pose(word[-1], s), home) for s in spots)

    n = 0
    for k, lead in product(range(1, 5), "AB"):
        word = "".join("AB"[(i + (lead == "B")) % 2] for i in range(2 * k + 1))
        for rho in (F(1, 4), F(1, 2), F(7, 8), F(1), F(9, 8), F(3, 2), F(2)):
            slope = 1 + 2 * k * (rho - 1) if lead == "A" else -1 + 2 * (k - 1) * (rho - 1)
            free = 4 * k + 4 + 2 * rho + min(0, slope)
            for parts in range(1, 6):
                extra = slope / parts if slope > 0 and parts % 2 else 0
                assert offset(word, rho, parts) == free + extra, (word, rho, parts)
                n += 1
    m = 0
    for b in range(2, 14):
        for a in range(1, b):
            if gcd(a, b) == 1:
                up, down, seen, queue = 1 + F(a, b), 2 - F(a, b), {F(3, 2)}, [F(3, 2)]
                while queue:
                    x = queue.pop()
                    for y in (min(F(3, 2), x + up), max(F(-3, 2), x - down)):
                        if y not in seen:
                            seen.add(y)
                            queue.append(y)
                assert len(seen) == 3 * b // gcd(3, a + b) + 1, (a, b)
                m += 1
    z = 0
    for h, j, r in product(range(1, 4), range(1, 5), range(1, 6)):
        room = {"E": [(x, y) for y in range(h + 1) for x in range(2 + h - y, 3 + h)],
                "O": [(x, y) for y in range(h + 1) for x in (0, 1)]}
        value = {(0, 0): 0}
        for c in "O" + "EO" * r:
            value = {q: min(value[p] + abs(p[0] - q[0]) + j * abs(p[1] - q[1]) for p in value) for q in room[c]}
        assert min(v + p[0] + j * p[1] for p, v in value.items()) == 2 + 2 * r + 2 * h * min(r, j)
        z += 1
    print(f"closed formulas: {n} half-step prices, {m} state counts and {z} triangle prices match")


def arm_prices():
    """fold_budget.md: the seven critical bends of the four-link arm."""
    def price(links, drop=.125):
        lo, hi = 0., min(links)
        for _ in range(100):
            h = (lo + hi) / 2
            lo, hi = (h, hi) if sum(x - sqrt(x * x - h * h) for x in links) < drop else (lo, h)
        return round(sum(asin(h / x) for x in links), 6)

    assert [price([1] * k) for k in (1, 2, 3)] == [.505361, .710842, .869061]
    assert [price([.25] + [1] * k) for k in range(4)] == [1.047198, 1.15245, 1.251148, 1.343944]
    print("folding arm: seven critical bends reproduced to six decimals")


# ---------------------------------------------------------------- tilt
def seven_pads():
    """tilt_sharp.md: the seven-pad tournament needs three arrival axes, and its table is valid."""
    out = [sorted((i + d) % 7 for d in (1, 2, 4)) for i in range(7)]
    place = ((4, 6, 0, 2, 5, 1, 3), (5, 2, 4, 1, 6, 0, 3), (2, 4, 5, 6, 1, 3, 0))
    arrival, launch = (0, 1, 0, 1, 1, 1, 2), ("212", "202", "221", "200", "020", "220", "100")
    sides = [set() for _ in range(7)]
    for i in range(7):
        used = set()
        for j, axis in zip(out[i], map(int, launch[i])):
            assert axis not in (arrival[i], arrival[j])
            used.add((axis, place[axis][j] > place[axis][i]))
            sides[j].add(place[arrival[j]][j] > place[arrival[j]][i])
        assert len(used) == 3
    assert all(len(s) == 1 for s in sides)

    def acyclic(pads):
        pads = set(pads)
        while pads:
            ends = {v for v in pads if not pads & set(out[v])}
            if not ends:
                return False
            pads -= ends
        return True

    for mask in range(128):
        one, two = [[i for i in range(7) if (mask >> i & 1) == side] for side in (0, 1)]
        assert not (acyclic(one) and acyclic(two))
        if not one or not two:
            continue
        # With two arrival axes, every arc between the classes launches on the third axis.
        cross = [[j for j in out[i] if (mask >> i ^ mask >> j) & 1] for i in range(7)]
        if max(map(len, cross)) <= 2:
            tight = [(i, *c) for i, c in enumerate(cross) if len(c) == 2]
            assert not any(all((p[a] - p[i]) * (p[b] - p[i]) < 0 for i, a, b in tight) for p in permutations(range(7)))
    print("seven pads: no split into two acyclic classes, no two arrival axes, three-axis table valid")


if __name__ == "__main__":
    for check in (worst_escape, census, crescent_missions, night_line, claw_rings, three_clocks, cap_saving,
                  combs, marked_dial, lever_bank, rounding_formulas, arm_prices, seven_pads):
        check()
    print("All searches finished. No counterexample in the ranges above.")
