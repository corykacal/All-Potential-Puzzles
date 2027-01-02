"""Check raw_types.py against slower methods on small random puzzles and known numbers.

Run python -B lab/test_raw_types.py. It takes about a minute.
"""

import csv
import os
import random
import sys
from collections import Counter, deque
from itertools import combinations, permutations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import raw_types as R
import raw_types_puzzles as P
import raw_types_holes as H

rnd = random.Random(20)


def random_puzzle(n, density, two_way=False, goals=1):
    while True:
        edges = [(a, b, rnd.randrange(3)) for a in range(n) for b in range(n) if a != b and rnd.random() < density]
        p = R.Puzzle.from_graph("random", 0, set(rnd.sample(range(n), goals)), edges, two_way=two_way)
        g = R.Graph(p)
        if any(g.goal):
            return p, g


def related(g, h, out_g, out_h):
    """Largest matching between the positions of two puzzles, found by striking out pairs."""
    pairs = {(p, q) for p in range(g.n) for q in range(h.n) if g.goal[p] == h.goal[q]}
    while True:
        bad = {(p, q) for p, q in pairs
               if any(all((x, y) not in pairs for y in out_h[q]) for x in out_g[p])
               or any(all((x, y) not in pairs for x in out_g[p]) for y in out_h[q])}
        if not bad:
            return pairs
        pairs -= bad


def closure(g):
    return [[q for q, d in enumerate(R.spread(g.out, [p])) if d is not None] for p in range(g.n)]


def test_forms():
    seen = Counter()
    for _ in range(700):
        g = random_puzzle(rnd.randint(2, 6), rnd.choice((.2, .35, .6)), rnd.random() < .5, rnd.choice((1, 1, 2)))[1]
        h = random_puzzle(rnd.randint(2, 6), rnd.choice((.2, .35, .6)), rnd.random() < .5, rnd.choice((1, 1, 2)))[1]
        own = related(g, g, g.out, g.out)
        assert len({frozenset(q for q in range(g.n) if (p, q) in own) for p in range(g.n)}) == len(R.fair_form(g)[2])
        same = (0, 0) in related(g, h, g.out, h.out)
        assert same == (R.fair_form(g) == R.fair_form(h))
        cg, ch = closure(g), closure(h)
        own = related(g, g, cg, cg)
        assert len({frozenset(q for q in range(g.n) if (p, q) in own) for p in range(g.n)}) == len(R.stretched_form(g)[1])
        weak = (0, 0) in related(g, h, cg, ch)
        assert weak == (R.stretched_form(g) == R.stretched_form(h))
        seen[same, weak] += 1
        # With solved positions made final one number has to decide the stretched form.
        a, b = [R.Graph(R.Puzzle("x", "x", 0, set(i for i in range(k.n) if k.goal[i]),
                                 lambda s, k=k: [] if k.goal[s] else [(q, 0, q) for q in k.out[s]])) for k in (g, h)]
        assert (R.stretched_form(a) == R.stretched_form(b)) == (R.stretched_number(g) == R.stretched_number(h))
    assert all(seen[k] > 20 for k in ((True, True), (False, True), (False, False))), seen


def partitions(n):
    return R.groupings(n)


def test_counting():
    for _ in range(300):
        g = random_puzzle(rnd.randint(2, 6), .4, rnd.random() < .5)[1]
        good = [c for c in partitions(g.n)
                if all(c[p] != c[q] or g.goal[p] == g.goal[q] and Counter(c[x] for x in g.out[p]) == Counter(c[x] for x in g.out[q])
                       for p, q in combinations(range(g.n), 2))]
        assert min(max(c) + 1 for c in good) == len(R.fair_form(g, True)[2])


def test_same_graph():
    hits = 0
    for _ in range(1500):
        n = rnd.randint(2, 5)
        graphs = []
        for _ in range(2):
            label = [rnd.randrange(2) for _ in range(n)]
            graphs.append((label, [(a, b, rnd.randrange(2)) for a in range(n) for b in range(n) if a != b and rnd.random() < .5]))
        (la, ea), (lb, eb) = graphs
        if rnd.random() < .5:
            t = rnd.sample(range(n), n)
            lb = [la[t.index(i)] for i in range(n)]
            eb = [(t[a], t[b], w) for a, b, w in ea]
        true = any(all(la[i] == lb[t[i]] for i in range(n)) and Counter((t[a], t[b], w) for a, b, w in ea) == Counter(eb)
                   for t in permutations(range(n)))
        found = R.same_graph((la, ea), (lb, eb))
        assert isinstance(found, list) == true
        if true:
            assert R.quick_key(la, ea) == R.quick_key(lb, eb)
            hits += 1
    assert hits > 300


def times(g, h):
    """Play two puzzles side by side."""
    edges = [((a, b), (c, b), 0) for a in range(g.n) for c in g.out[a] for b in range(h.n)]
    edges += [((a, b), (a, d), 1) for b in range(h.n) for d in h.out[b] for a in range(g.n)]
    rnd.shuffle(edges)
    return R.Graph(R.Puzzle.from_graph("product", (0, 0), {(0, 0)}, edges))


def factors_by_distance(g):
    """Prime factors of an undirected graph from all distances: two edges belong together if
    d(a,c)+d(b,e) differs from d(a,e)+d(b,c), or if they meet and no other place joins their ends."""
    d = [R.spread(g.near, [p]) for p in range(g.n)]
    edges = [(a, b) for a in range(g.n) for b in g.near[a] if a < b]
    u = R.Union(len(edges))
    for i, (a, b) in enumerate(edges):
        for j, (c, e) in enumerate(edges[:i]):
            meet = {a, b} & {c, e}
            if d[a][c] + d[b][e] != d[a][e] + d[b][c]:
                u.join(i, j)
            elif meet:
                x = meet.pop()
                y, z = [(set(k) - {x}).pop() for k in ((a, b), (c, e))]
                if set(g.near[y]) & set(g.near[z]) == {x}:
                    u.join(i, j)
    sizes = []
    for r in {u.find(i) for i in range(len(edges))}:
        v = R.Union(g.n)
        for i, (a, b) in enumerate(edges):
            if u.find(i) != r:
                v.join(a, b)
        sizes.append(len({v.find(p) for p in range(g.n)}))
    return sorted(sizes)


def test_parts():
    for _ in range(250):
        g, h = [random_puzzle(rnd.randint(2, 5), rnd.choice((.3, .5, .9)), True)[1] for _ in "ab"]
        a, b = R.independent_parts(g), R.independent_parts(h)
        assert a == factors_by_distance(g)
        m = times(g, h)
        assert R.independent_parts(m) == sorted(a + b) == factors_by_distance(m)
        # One-way moves: the parts of a product are the parts of its factors.
        g, h = [random_puzzle(rnd.randint(2, 4), .6)[1] for _ in "ab"]
        m = times(g, h)
        if m.n == g.n * h.n:
            assert R.independent_parts(m) == sorted(R.independent_parts(g) + R.independent_parts(h))


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                rows[i] = [a ^ b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def test_loops():
    filled = 0
    for _ in range(300):
        s = H.sample_board(rnd, rnd.randint(4, 10))
        edges = H.links(s)
        moves = H.arrows(s, edges, [rnd.choice((0, 1, 2, 3, 3, 3)) for _ in edges])
        g = R.Graph(R.Puzzle.from_graph("x", 0, {0}, moves))
        place = [s[i] for i in g.states]
        plain = sorted({tuple(sorted((a, b))) for a in range(g.n) for b in g.out[a]})
        number = {e: i for i, e in enumerate(plain)}
        squares = set()
        for p in range(g.n):
            for q, r in product(g.out[p], repeat=2):
                i = [x != y for x, y in zip(place[p], place[q])].index(True)
                j = [x != y for x, y in zip(place[p], place[r])].index(True)
                if i != j:
                    want = tuple(place[q][k] if k == i else place[r][k] for k in range(len(place[p])))
                    for t in set(g.out[q]) & set(g.out[r]):
                        if place[t] == want:
                            squares.add(tuple(sorted(number[tuple(sorted(e))] for e in ((p, q), (p, r), (q, t), (r, t)))))
        rows = [[int(i in sq) for i in range(len(plain))] for sq in squares]
        raw = len(plain) - g.n + 1
        assert R.loops(g) == (raw, raw - rank(rows))
        filled += bool(rows)
        # If only swaps make loops then no loop is odd.
        assert R.loops(g)[1] or R.two_colourable(g)
    assert filled > 50


def test_group_order():
    for _ in range(200):
        n = rnd.randint(2, 5)
        gens = [tuple(rnd.sample(range(n), n)) for _ in range(rnd.randint(1, 3))]
        seen, queue = {tuple(range(n))}, [tuple(range(n))]
        for x in queue:
            for g in gens:
                y = tuple(g[i] for i in x)
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        assert R.group_order(gens) == len(seen)
    face = P.cube_turns()
    assert R.group_order([face["R"], face["U"], face["F"]]) == 3674160
    assert R.group_order(list(face.values())) == 24 * 3674160


def test_solutions():
    """Count shortest solutions and changes of the moving piece by listing them all."""
    for _ in range(300):
        p, g = random_puzzle(rnd.randint(3, 7), .35, rnd.random() < .5)
        if g.goal[0]:
            continue
        ahead = R.spread(g.out, [0])
        ends = [d for d, goal in zip(ahead, g.goal) if goal]
        f, _ = R.fingerprint(p)
        assert f["shortest"] == min(ends)
        plays = [[(0, None)]]
        for _ in range(min(ends)):
            plays = [play + [(to, piece)] for play in plays for to, _, piece, _ in g.arcs[play[-1][0]]]
        plays = [play for play in plays if g.goal[play[-1][0]]]
        assert f["solutions"] == len({tuple(s for s, _ in play) for play in plays})
        assert f["changes"] == min(sum(a[1] != b[1] for a, b in zip(play[1:], play[2:])) for play in plays)


def test_twins():
    """The twins of the note, and two puzzles that must not be confused."""
    names = {p.name: p for p in P.sample()}
    f = {n: R.fingerprint(names[n])[0] for n in names if R.Graph(names[n]).n <= 600}

    def copy(a, b):
        return isinstance(R.same_graph(R.marked(R.Graph(names[a])), R.marked(R.Graph(names[b]))), list)
    for a, b in (("Pancakes 3", "Cube 2 by 2 by 1"), ("Pancakes 3", "Sorting 3 books by swapping neighbours"),
                 ("Lights Out 3 by 3", "Merlin 3 by 3"), ("Lights Out 2 by 2", "Suitcase packed in any order, 4 things"),
                 ("Lock with 3 dials of 4 digits", "Six light switches"), ("Hanoi 3 discs on 3 pegs", "Monsters passing three globes"),
                 ("Four knights change places, 3 by 3", "Four trains on a ring of 8 stations"),
                 ("Chinese rings 4", "SpinOut with 4 spinners"), ("Nested bowls, 5 deep", "Bar held by a bolt"),
                 ("Jugs 3 and 5 with a tap, measure 4", "Jugs 8, 5 and 3 without a tap, measure 4")):
        assert copy(a, b) and f[a]["counting_key"] == f[b]["counting_key"], (a, b)
    for a, b in (("Wolf, goat and cabbage", "Chinese rings 3 with only the last ring on"), ("5 queens", "Nested bowls, 5 deep"),
                 ("3 jealous couples", "Missionaries and cannibals 3 and 3"), ("3-puzzle 2 by 2", "Exchange, Open rule"),
                 ("Cube 2 by 2 by 2 with half turns only", "Lights Out 2 by 2")):
        assert f[a]["fair_key"] == f[b]["fair_key"] and not copy(a, b), (a, b)
    assert f["Pancakes 4"]["positions"] == f["Cube 2 by 2 by 2 with half turns only"]["positions"]
    assert f["Pancakes 4"]["fair_key"] != f["Cube 2 by 2 by 2 with half turns only"]["fair_key"]
    assert f["Lights Out 3 by 3"]["parts"] == "x".join("2" * 9)
    assert f["House of Santa Claus in one line"]["solutions"] == 44
    assert f["3 jealous couples"]["solutions"] == 486
    assert f["Pyraminx Duo"]["positions"] == 324 and f["Floppy cube 3 by 3 by 1"]["positions"] == 192
    return f


def test_table(f):
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "raw_types.csv"), encoding="utf-8") as h:
        rows = {r["name"]: r for r in csv.DictReader(h)}
    assert set(rows) == {p.name for p in P.sample()}
    for name, x in f.items():
        for k in R.COLUMNS:
            v = x.get(k)
            assert rows[name][k] == ("" if v is None else str(int(v) if isinstance(v, bool) else v)), (name, k)
    assert all(H.possible(H.kind(r)) for r in rows.values())


if __name__ == "__main__":
    for t in (test_forms, test_counting, test_same_graph, test_parts, test_loops, test_group_order, test_solutions):
        t()
        print("ok", t.__name__, flush=True)
    test_table(test_twins())
    print("ok test_twins, test_table")
