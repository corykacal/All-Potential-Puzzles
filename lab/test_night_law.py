"""Two-key Night Line with arbitrary permitted pairs. See research/travel/night_law.md."""
import unittest
from collections import Counter, deque
from heapq import heappop, heappush
from itertools import product

if __package__:
    from . import hand_trial as game
else:
    import hand_trial as game


def pairs(n):
    """All potentially useful pairs of occupied centers, numbered from 1."""
    return [(i, m) for m in range(3, n+1) for i in range(1, m-1)]


def split(labels):
    return {(i, m) for i, m in pairs(len(labels)) if labels[i-1] != labels[m-1]}


def pivots(n, allowed):
    """Latest compatible parking row for each crossing."""
    r = [0]*(n+1)
    for i, m in allowed:
        if 1 <= i < m-1 and m <= n:
            r[m] = max(r[m], i)
    return r


def law(prices, allowed):
    """Minimum cost and log2 number of shortest click scripts (unit clock)."""
    n = len(prices)
    r = pivots(n, allowed)
    d, bits = 0, 0
    a, b = [0], [0]
    for m, c in enumerate(prices, 1):
        old_d, old_bits = d, bits
        d = 2*(c + old_d - a[r[m]])
        bits = 2*(old_bits - b[r[m]])
        a.append(d - old_d - c)
        b.append(bits - old_bits - int(m >= 3 and (1, m) in allowed))
    return d, bits


def script(n, allowed):
    """One optimal script, emitting clicks without retaining the whole path."""
    if n < 1:
        raise ValueError("need a positive number of rows")
    r = pivots(n, allowed)

    def play(m, i, j, reverse):
        sign = -1 if reverse else 1
        if m == 1:
            yield from (sign,)*(2-i)
        elif i == m:
            if not reverse:
                yield m
            yield from play(m-1, j, 0, not reverse)
            if reverse:
                yield -m
        else:
            if reverse:
                i, j = j, i
            yield from play(m-1, i, r[m], False)
            yield sign*m
            yield sign*m
            yield from play(m-1, j, r[m], True)
    yield from play(n, 0, 0, False)


def wiring(n):
    """Independent graph on directly traced circuits before restricting pairs."""
    occupied = {}
    for word in product("LCR", repeat=n):
        state = "".join(word)
        if state.count("C") <= 2 and game.trace(state) == 1:
            occupied[state] = tuple(i for i, c in enumerate(state, 1) if c == "C")
    edges = {}
    for state in occupied:
        edges[state] = []
        for i, c in enumerate(state):
            for new in ("LR" if c == "C" else "C"):
                other = state[:i] + new + state[i+1:]
                if other in occupied:
                    edges[state].append((other, i))
    return edges, occupied


def restrict(graph, allowed):
    edges, occupied = graph
    ok = {v for v, pair in occupied.items() if len(pair) < 2 or pair in allowed}
    return {v: [(w, i) for w, i in edges[v] if w in ok] for v in ok}


def distances(edges, home):
    queue, dist, count = deque([home]), {home: 0}, {home: 1}
    while queue:
        v = queue.popleft()
        for w, _ in edges[v]:
            if w not in dist:
                dist[w], count[w] = dist[v]+1, 0
                queue.append(w)
            if dist[w] == dist[v]+1:
                count[w] += count[v]
    return dist, count


def minimum(edges, prices):
    home, goal = "L"*len(prices), "L"*(len(prices)-1)+"R"
    queue, dist = [(0, home)], {home: 0}
    while queue:
        cost, v = heappop(queue)
        if dist[v] != cost:
            continue
        if v == goal:
            return cost
        for w, i in edges[v]:
            new = cost + prices[i]
            if w not in dist or new < dist[w]:
                dist[w] = new
                heappush(queue, (new, w))
    raise AssertionError("missing route")


class TwoKeyLaw(unittest.TestCase):
    def check_graph(self, n, graph, allowed):
        edges = restrict(graph, allowed)
        home, goal = "L"*n, "L"*(n-1)+"R"
        d, count = distances(edges, home)
        back, _ = distances(edges, goal)
        total, bits = law([1]*n, allowed)
        self.assertEqual((d[goal], count[goal]), (total, 1 << bits), allowed)

        # Every shortest route passes through the same states apart from
        # isolated two-way choices that merge again on the very next click.
        widths = Counter(k for v, k in d.items() if k + back[v] == total)
        self.assertEqual(Counter(widths.values()), Counter({1: total+1-bits, 2: bits}))
        self.assertFalse(any(widths[k] == widths[k+1] == 2 for k in range(total)))

        state = home
        visits = Counter()
        for move in script(n, allowed):
            w = game.step(state, move)
            self.assertIn((w, abs(move)-1), edges[state])
            state = w
            visits[abs(move)] += 1
        self.assertEqual((state, sum(visits.values())), (goal, total))
        for row in range(1, n+1):
            cost = [int(row == i) for i in range(1, n+1)]
            self.assertEqual(minimum(edges, cost), visits[row])
            self.assertEqual(law(cost, allowed)[0], visits[row])
        if n <= 5:
            self.check_transfers(n, edges, allowed)

    def check_transfers(self, n, edges, allowed):
        starts = ["L"*n, "C"+"L"*(n-1)]
        starts += ["L"*(i-2)+"RC"+"L"*(n-i) for i in range(2, n+1)]
        goals = [x[:-1]+"R" for x in starts[:-1]]
        a, b = [0], [0]
        price, bits = 0, 0
        for m in range(1, n+1):
            old_price, old_bits = price, bits
            price, bits = law([1]*m, allowed)
            a.append(price - old_price - 1)
            b.append(bits - old_bits - int((1, m) in allowed))
        for i, x in enumerate(starts):
            d, count = distances(edges, x)
            for j, y in enumerate(goals):
                self.assertEqual(d[y], price - a[i] - a[j])
                self.assertEqual(count[y], 1 << (bits - b[i] - b[j]))

    def test_every_pair_table_through_six(self):
        for n in range(1, 7):
            graph, legal = wiring(n), pairs(n)
            for flags in product((False, True), repeat=len(legal)):
                allowed = {p for p, yes in zip(legal, flags) if yes}
                self.check_graph(n, graph, allowed)
                full = all((m-2, m) in allowed for m in range(3, n+1))
                self.assertEqual(law([1]*n, allowed)[0] == law([1]*n, set(legal))[0], full)

    def test_balanced_locks(self):
        expected = dict(AAABBB=60, AABABB=72, AABBAB=60, AABBBA=60,
                        ABAABB=56, ABABAB=92, ABABBA=64, ABBAAB=52,
                        ABBABA=72, ABBBAA=60)
        for layout, optimum in expected.items():
            self.assertEqual(law([1]*6, split(layout))[0], optimum)
        moves = tuple(script(6, split("ABBAAB")))
        self.assertEqual(law([1]*6, split("ABBAAB")), (52, 4))
        self.assertEqual(list(map(abs, moves)).count(1), 20)
        self.assertEqual(game.replay(6, 2, moves)[26], "LLRCRC")
        self.assertNotIn((1, 3), split("ABABAB"))
        self.assertEqual(game.replay(6, 2, moves)[6], "CRCLLL")
        edges = restrict(wiring(6), split("ABBAAB"))
        d, _ = distances(edges, "LLLLLL")
        back, _ = distances(edges, "LLLLLR")
        widths = Counter(k for v, k in d.items() if k+back[v] == 52)
        self.assertEqual(sorted(k for k in widths if widths[k] == 2), [14, 18, 34, 38])
        other = list(moves)
        for k in (14, 18, 34, 38):
            other[k-1], other[k] = other[k], other[k-1]
        states = game.replay(6, 2, other)
        for x, y in zip(states, states[1:]):
            self.assertIn(y, {w for w, _ in edges[x]})

    def test_fixed_clock_spectrum(self):
        u = [2, 4, 4, 4]
        for n in range(5, 15):
            if n-5 == len(u):
                u.append(u[-1] + 2*u[-4])
            mandatory = {(m-2, m) for m in range(3, n+1)}
            all_bits = set()
            full, max_bits = law([1]*n, set(pairs(n)))
            for flags in product((0, 1), repeat=n-5):
                extras = {(1, m) for m, b in enumerate(flags, 4) if b}
                cost, bits = law([1]*n, mandatory | extras)
                self.assertEqual(cost, full)
                self.assertEqual(bits, u[n-5] + sum(u[n-m-2] for _, m in extras))
                all_bits.add(bits)
            self.assertEqual(all_bits, set(range(u[n-5], max_bits+1, 2)))

    def test_removable_cover(self):
        graph = wiring(8)
        for cover, count in [((4, 5, 6), 16), ((5, 6), 256), ((), 16384)]:
            allowed = set(pairs(8)) - {(1, m) for m in cover}
            self.check_graph(8, graph, allowed)
            clicks, bits = law([1]*8, allowed)
            self.assertEqual((clicks, 1 << bits), (132, count))

    def test_unrestricted_two_keys(self):
        clicks = [0, 2, 6, 12]
        for m in range(4, 65):
            clicks.append(clicks[-1] + 2*clicks[m-4] + 8)
        for n in range(1, 65):
            allowed = set(pairs(n))
            total, bits = law([1]*n, allowed)
            self.assertEqual(total, clicks[n])
            for row in range(1, n+1):
                t = n-row+1
                price = [int(row == j) for j in range(1, n+1)]
                self.assertEqual(law(price, allowed)[0], clicks[t]-clicks[t-1])
            if n >= 4:
                self.assertEqual(bits + law([1]*(n-2), set(pairs(n-2)))[1], clicks[n-4])
            if 7 <= n <= 10:
                self.check_graph(n, wiring(n), allowed)
        self.assertEqual(law([1]*10, set(pairs(10))), (316, 38))

    def test_isolated_track_and_third_key(self):
        edges, _ = wiring(5)
        self.assertEqual(edges["RRCRC"], [])
        self.assertEqual(game.trace("CRCRC"), 1)
        self.assertEqual(game.step("CRCRC", 1), "RRCRC")
        self.assertEqual(game.trace("RRCR"), 2)
        self.assertEqual(game.trace("RRCRC"), 1)


if __name__ == "__main__":
    unittest.main()
