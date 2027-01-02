"""Checks for research/bars/endless_bars.md. Run with python -B lab/test_endless_bars.py."""
import random
import unittest
from collections import deque
from itertools import product

import endless_bars as eb


def undirected_runs(prog, start, cap):
    """Distances from a configuration when computation steps may also be undone. A test costs
    `zero` moves and a change costs `change` moves, so this is a shortest path with weights."""
    import heapq
    states = {s for p, _, _, n in eb.targets(prog) for s in (p, n)}
    near = {}
    for p in states:
        for a in range(cap + 1):
            for b in range(cap + 1):
                c = (p, a, b)
                n = eb.after(prog, c)
                if n and max(n[1:]) <= cap:
                    w = "zero" if n[1:] == c[1:] else "change"
                    near.setdefault(c, []).append((n, w))
                    near.setdefault(n, []).append((c, w))
    return near, heapq


def weighted(near, heapq, start, cost):
    dist, heap = {start: 0}, [(0, start)]
    while heap:
        d, c = heapq.heappop(heap)
        if d > dist[c]:
            continue
        for n, w in near.get(c, ()):
            if d + cost[w] < dist.get(n, 10**9):
                dist[n] = d + cost[w]
                heapq.heappush(heap, (d + cost[w], n))
    return dist


def random_program(rng, n, loops=False):
    names = [f"s{i}" for i in range(n)]
    prog = {}
    for p in names[:-1]:
        other = [s for s in names if s != p or loops]
        c = rng.randrange(2)
        if rng.random() < .45:
            prog[p] = ("inc", c, rng.choice(other))
        else:
            z = rng.choice(other)
            prog[p] = ("dec", c, z, rng.choice(other))
    return prog


class Simulation(unittest.TestCase):
    def compare(self, prog, conf, cap, star):
        near, hq = undirected_runs(prog, conf, cap)
        if star:
            m = eb.star_machine(prog)
            pose, top = m.pose, m.period * (cap + 1) - 1
        else:
            m = eb.dial_machine(prog)
            pose, top = (lambda c: (c[0], 3 * c[1], 3 * c[2])), 3 * cap
        found = m.flood(pose(conf), (top, top))
        if star:                       # a name of a state on both bars marks a configuration
            n = len(m.states)
            rest = {p for p in found if p[0] == "c" and p[1] % m.period == p[2] % m.period < 2 * n}
            self.assertEqual(rest, {pose(c) for c in weighted(near, hq, conf, dict(zero=1, change=1))})
        else:
            states = {c[0] for c in near} | {conf[0]}
            want = weighted(near, hq, conf, dict(zero=2, change=7))
            self.assertEqual({p: d for p, d in found.items() if p[0] in states},
                             {pose(c): d for c, d in want.items()})
        # no pose has more neighbours than its configuration has steps, so nothing else can happen
        for p in found:
            if (p[0] not in prog and not star) and isinstance(p[0], tuple):
                self.assertLessEqual(len(list(m.steps(p))), 2)

    def test_collatz(self):
        m = eb.dial_machine(eb.COLLATZ)
        for n in range(1, 8):
            conf = ("A", n, 0)
            steps = eb.run(eb.COLLATZ, conf)
            self.assertEqual(steps[-1], ("H", 0, 0))
            high = 3 * max(max(c[1:]) for c in steps)
            d = m.flood((conf[0], 3 * n, 0), (high, high))[("H", 0, 0)]
            self.assertEqual(d, sum(2 if a[1:] == b[1:] else 7 for a, b in zip(steps, steps[1:])))
        self.assertEqual(len(m.dial), 58)

    def test_random_programs(self):
        rng = random.Random(1)
        for k in range(60):
            prog = random_program(rng, rng.randrange(2, 6))
            conf = ("s0", rng.randrange(4), rng.randrange(4))
            self.compare(prog, conf, 5, False)
            if k < 25:
                self.compare(prog, conf, 3, True)
            self.compare(random_program(rng, rng.randrange(2, 6), True), conf, 5, False)

    def test_collatz_star(self):
        self.compare(eb.COLLATZ, ("A", 3, 0), 5, True)


class FourStraightBars(unittest.TestCase):
    def compare(self, prog, conf, cap):
        near, hq = undirected_runs(prog, conf, cap)
        m = eb.FourBars(prog)
        found = m.flood(m.pose(conf), (4 * cap + 3, 2 * cap))
        rest = {}
        for u, v, x, y in found:
            if x % 4 == 0:              # the ruler u is held in the block of a state
                _, p, k = m.u[u]
                self.assertEqual((y % 2, m.kind(y // 2)), (0, k))
                rest.setdefault((p, x // 4, y // 2), set()).add(v)
        self.assertEqual(set(rest), set(weighted(near, hq, conf, dict(zero=1, change=1))))
        for c, free in rest.items():    # in every configuration the ruler v is free
            self.assertEqual(len(free), len(m.v))

    def test_random_programs(self):
        rng = random.Random(7)
        for _ in range(25):
            prog = random_program(rng, rng.randrange(2, 4))
            self.compare(prog, ("s0", rng.randrange(3), rng.randrange(3)), rng.choice([3, 5]))
            prog = random_program(rng, rng.randrange(2, 4), True)
            self.compare(prog, ("s0", rng.randrange(3), rng.randrange(3)), 3)


class StraightDial(unittest.TestCase):
    def test_windows(self):
        rng = random.Random(2)
        for _ in range(400):
            top, k = rng.randrange(0, 5), rng.randrange(1, 4)
            size = [rng.randrange(1, 5 if k == 3 else 8) for _ in range(k)]
            tracks = []
            for n in size:            # random trees and some rings as tracks
                t = {i: set() for i in range(n)}
                for i in range(1, n):
                    eb.link(t, i, rng.choice([i - 1, i - 1, rng.randrange(i)]))
                if n > 2 and rng.random() < .3:
                    eb.link(t, 0, n - 1)
                tracks.append(t)
            p = rng.choice([.5, .65, .8])
            rules = [{(q, x) for q in range(top + 1) for x in range(n) if rng.random() < p} for n in size]
            poses = [v for v in product(range(top + 1), *map(range, size))
                     if all((v[0], x) in r for x, r in zip(v[1:], rules))]
            comp, left = {}, set(poses)
            for v in poses:
                if v in comp:
                    continue
                comp[v], todo = v, [v]
                while todo:
                    w = todo.pop()
                    new = [(w[0] + e, *w[1:]) for e in (1, -1)]
                    new += [(*w[:i + 1], y, *w[i + 2:]) for i in range(k) for y in tracks[i][w[i + 1]]]
                    for u in new:
                        if u in left and u not in comp:
                            comp[u] = v
                            todo.append(u)
            names = {v: eb.window(tracks, rules, top, v) for v in poses}
            seen = {}
            for v in poses:
                self.assertEqual(seen.setdefault(names[v], comp[v]), comp[v])
            self.assertEqual(len(seen), len(set(comp.values())))


class OneEndlessBar(unittest.TestCase):
    def test_height(self):
        rng = random.Random(3)
        tight = 0
        for _ in range(300):
            m, period, t = rng.randrange(2, 6), rng.randrange(1, 5), rng.randrange(0, 4)
            p = rng.choice([.5, .65, .8])
            table = [[rng.random() < p for _ in range(t + period)] for _ in range(m)]
            dial = {q: set() for q in range(m)}
            for q in range(1, m):
                eb.link(dial, q, rng.randrange(q))
            if m > 2 and rng.random() < .5:
                eb.link(dial, 0, m - 1)
            rule = lambda q, x: table[q][x if x < t else t + (x - t) % period]
            mac = eb.Machine(dial, [rule])
            base = t + rng.randrange(4)
            bound = eb.one_bar_height(m, period, t, base)
            far = bound + 3 * m * period
            for q in range(m):
                if rule(q, base):
                    big = mac.flood((q, base), (far,))
                    small = mac.flood((q, base), (bound,))
                    low = lambda f: {v for v in f if v[1] <= base}
                    self.assertEqual(low(big), low(small))
                    tight += low(big) != low(mac.flood((q, base), (base,)))
        self.assertGreater(tight, 10)


class NoEnds(unittest.TestCase):
    def test_periodic(self):
        rng = random.Random(4)
        for _ in range(120):
            m, per = rng.randrange(1, 4), (rng.randrange(1, 4), rng.randrange(1, 4))
            p = rng.choice([.4, .6, .8])
            table = [{(q, x): rng.random() < p for q in range(m) for x in range(n)} for n in per]
            dial = [(q, rng.randrange(q)) for q in range(1, m)]
            ok = lambda q, x, y: table[0][q, x % per[0]] and table[1][q, y % per[1]]
            nodes = [v for v in product(range(m), range(per[0]), range(per[1])) if ok(*v)]
            arcs = []
            for q, x, y in nodes:
                if ok(q, x + 1, y):
                    arcs.append(((q, x, y), (q, (x + 1) % per[0], y), (int(x + 1 == per[0]), 0)))
                if ok(q, x, y + 1):
                    arcs.append(((q, x, y), (q, x, (y + 1) % per[1]), (0, int(y + 1 == per[1]))))
                arcs += [((q, x, y), (r, x, y), (0, 0)) for a, r in dial if a == q and ok(r, x, y)]
            pot, root, gens = eb.periodic_group(nodes, arcs, 2)
            if not nodes:
                continue
            q, x, y = nodes[0]
            w = 9                       # flood a large box and compare in the middle
            start, seen = (q, x, y), {(q, x, y)}
            todo = deque(seen)
            while todo:
                q, a, b = todo.popleft()
                new = [(q, a + 1, b), (q, a - 1, b), (q, a, b + 1), (q, a, b - 1)]
                new += [(r if q == s else s, a, b) for s, r in dial if q in (r, s)]
                for v in new:
                    if v not in seen and max(abs(v[1]), abs(v[2])) <= w * 3 and ok(*v):
                        seen.add(v)
                        todo.append(v)
            for q, a, b in product(range(m), range(-4, 5), range(-4, 5)):
                v, g = (q, a % per[0], b % per[1]), (a // per[0], b // per[1])
                if not ok(q, a, b):
                    continue
                want = root[v] == root[start] and eb.in_group(
                    [c - d + e for c, d, e in zip(g, pot[v], pot[start])], gens[root[start]])
                self.assertEqual((q, a, b) in seen, want)


class LongPlays(unittest.TestCase):
    def test_snake(self):
        for top in range(1, 12):
            for turns in range(1, 9):
                m = eb.snake_machine(top, 2 * turns)
                d = m.flood((0, 0, 0), (2 * turns, top))
                end = (0 if turns % 2 else 2, 2 * turns, 0 if turns % 2 else top)
                self.assertEqual(d[end], 4 * turns - 2 + (turns - 1) * top)

    def test_small_dials(self):
        self.assertEqual([eb.longest_play(2, n) for n in (2, 3, 4)], [3, 8, 11])
        self.assertEqual([eb.longest_play(3, n) for n in (2, 3)], [6, 12])


if __name__ == "__main__":
    unittest.main()
