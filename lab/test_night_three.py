"""Night Line with arbitrary key counts and hereditary center permissions.

python -B -m unittest lab.test_night_three
python -B lab/test_night_three.py
"""
import unittest
from collections import Counter
from heapq import heappop, heappush
from itertools import product

if __package__:
    from . import hand_trial as game
else:
    import hand_trial as game


def reserve(centers, last=6):
    """Three washers. Occupying both marked rows reserves the spare washer."""
    return len(centers) + int({last-2, last} <= centers) <= 3


def costs(prices, keys):
    """Optimum for all prefixes with interchangeable keys."""
    if keys < 1 or any(c < 0 for c in prices):
        raise ValueError("use positive key count and nonnegative prices")
    d = [0]
    span = 2*keys
    window = 0
    for m, c in enumerate(prices, 1):
        window += c
        if m > span:
            window -= prices[m-span-1]
        d.append(d[-1] + 2*(window + d[max(0, m-span)]))
    return d


def uniform(n, keys):
    """The maximizing parked rows at each crossing, independent of prices."""
    if keys < 1:
        raise ValueError("use positive key count")
    return [tuple(reversed(range(m-2, max(0, m-2*keys), -2))) for m in range(n+1)]


def optimize(prices, allowed):
    """Small general case. allowed is hereditary and permits all singleton sets."""
    d, a, pivots = [0], [0], [()]

    def choices(m, earlier=()):
        yield earlier
        for i in range(earlier[-1]+2 if earlier else 1, m-1):
            if allowed(frozenset((*earlier, i, m))):
                yield from choices(m, (*earlier, i))

    def value(rows):
        return sum(a[i] for i in rows)

    for m, c in enumerate(prices, 1):
        if c < 0 or not allowed(frozenset([m])):
            raise ValueError("nonnegative prices and all singleton placements required")
        t = max(choices(m), key=value)
        pivots.append(t)
        d.append(2*(c + d[-1] - value(t)))
        a.append(d[-1] - d[-2] - c)
    return d, a, pivots


def script(pivots, start=(), goal=()):
    """Stream X_start to Y_goal. Indices in start and goal are increasing."""
    def visit(m, left, right, reverse):
        sign = -1 if reverse else 1
        if m == 1:
            yield from (sign,)*(2-len(left))
        elif left and left[-1] == m:
            if not reverse:
                yield m
            yield from visit(m-1, right, left[:-1], not reverse)
            if reverse:
                yield -m
        else:
            if reverse:
                left, right = right, left
            yield from visit(m-1, left, pivots[m], False)
            yield sign*m
            yield sign*m
            yield from visit(m-1, right, pivots[m], True)
    if len(pivots) < 2:
        raise ValueError("need at least one row")
    yield from visit(len(pivots)-1, start, goal, False)


def centers(state):
    return frozenset(i for i, c in enumerate(state, 1) if c == "C")


def regular(state):
    return all(state[i] != "R" or state[i+1] == "C" for i in range(state.rfind("C")))


def position(n, parked, right=False):
    state = ["L"]*n
    for i in parked:
        state[i-1] = "C"
        if i > 1:
            state[i-2] = "R"
    if right:
        state[-1] = "R"
    return "".join(state)


def literal(n):
    """Independently trace the wires for every position including irregular ones."""
    valid = {}
    for letters in product("LCR", repeat=n):
        v = "".join(letters)
        if game.trace(v) == 1:
            valid[v] = centers(v)
    graph = {}
    for v in valid:
        graph[v] = []
        for i, c in enumerate(v):
            for to in ("LR" if c == "C" else "C"):
                w = v[:i] + to + v[i+1:]
                if w in valid:
                    graph[v].append((w, i))
    return valid, graph


def restrict(wiring, allowed, only_regular=False):
    valid, graph = wiring
    ok = {v for v, a in valid.items() if allowed(a) and (not only_regular or regular(v))}
    return {v: [(w, i) for w, i in graph[v] if w in ok] for v in ok}


def search(graph, prices, start):
    """Dijkstra. Path counts are used only for strictly positive prices."""
    d, count, queue = {start: 0}, {start: 1}, [(0, start)]
    while queue:
        cost, v = heappop(queue)
        if d[v] != cost:
            continue
        for w, i in graph[v]:
            value = cost + prices[i]
            if value < d.get(w, value+1):
                d[w], count[w] = value, 0
                heappush(queue, (value, w))
            if value == d[w] and prices[i] > 0:
                count[w] += count[v]
    return d, count


def families(n):
    """All hereditary tables on physically possible center sets through six rows."""
    possible = {frozenset(i for i, b in enumerate(bits, 1) if b)
                for bits in product((0, 1), repeat=n)
                if not any(x and y for x, y in zip(bits, bits[1:]))}
    required = {s for s in possible if len(s) <= 1}
    optional = sorted(possible - required, key=lambda s: (len(s), sorted(s)))

    def extend(i, sets):
        if i == len(optional):
            yield sets
            return
        yield from extend(i+1, sets)
        s = optional[i]
        if all(s-{j} in sets for j in s):
            yield from extend(i+1, sets | {s})
    yield from extend(0, required)


class NightThree(unittest.TestCase):
    def check_transfers(self, n, graph, prices, allowed, full=True):
        d, a, t = optimize(prices, allowed)
        parked = {tuple(sorted(centers(v))) for v in graph} if full else {()}
        for left in parked:
            src = position(n, left)
            best, _ = search(graph, prices, src)
            for right in parked:
                if n in right:
                    continue
                goal = position(n, right, True)
                expected = d[n] - sum(a[i] for i in left) - sum(a[j] for j in right)
                self.assertEqual(best[goal], expected, (src, goal))
                v, total = src, 0
                for move in script(t, left, right):
                    w = game.step(v, move)
                    self.assertIn((w, abs(move)-1), graph[v])
                    self.assertTrue(regular(w))
                    v, total = w, total + prices[abs(move)-1]
                self.assertEqual((v, total), (goal, expected))

    def test_hereditary(self):
        for n, expected in enumerate((1, 1, 2, 8, 72, 1706), 1):
            wiring = literal(n)
            for tested, table in enumerate(families(n), 1):
                allowed = table.__contains__
                graph = restrict(wiring, allowed)
                prices = [(i*7+3) % 11 + 1 for i in range(n)]
                self.check_transfers(n, graph, prices, allowed, full=n <= 5)
            self.assertEqual(tested, expected)

    def test_first_tradeoff(self):
        for n in range(1, 7):
            conflicts = 0
            for table in families(n):
                def ok(*rows):
                    return frozenset(rows) in table

                expected = (n == 6 and ok(1, 3, 6) and ok(4, 6) and ok(2, 4)
                            and not ok(1, 4, 6) and not ok(2, 4, 6))
                unit = optimize([1]*n, table.__contains__)[0][-1]
                individual = 0
                for i in range(n):
                    prices = [int(j == i) for j in range(n)]
                    individual += optimize(prices, table.__contains__)[0][-1]
                self.assertEqual(individual < unit, expected)
                conflicts += expected
            self.assertEqual(conflicts, 40 if n == 6 else 0)

    def test_all_supplies(self):
        for n in range(1, 9):
            wiring = literal(n)
            for k in range(1, (n+1)//2 + 1):
                allowed = lambda s: len(s) <= k
                graph = restrict(wiring, allowed)
                self.check_transfers(n, graph, [1]*n, allowed)
                moves = tuple(script(uniform(n, k)))
                states = game.replay(n, k, moves)
                self.assertTrue(all(map(regular, states)))
                self.assertEqual(len(moves), costs([1]*n, k)[-1])
                for i in range(n):
                    prices = [int(i == j) for j in range(n)]
                    optimum = search(graph, prices, "L"*n)[0]["L"*(n-1)+"R"]
                    self.assertEqual(costs(prices, k)[-1], optimum)
                    self.assertEqual(sum(abs(x) == i+1 for x in moves), optimum)

    def test_detours_change_multiplicity(self):
        wiring = literal(8)
        for simple, ways in [(False, 1296), (True, 729)]:
            graph = restrict(wiring, lambda s: len(s) <= 3, simple)
            d, count = search(graph, [1]*8, "LLLLLLLL")
            self.assertEqual((d["LLLLLLLR"], count["LLLLLLLR"]), (82, ways))
        self.assertEqual(game.trace("RRCRC"), 1)
        self.assertEqual(game.trace("RRCR"), 2)

    def test_six_rows(self):
        graph = restrict(literal(6), reserve)
        common = (1, 1, 2, 2, -1, 3, 3, 1, -2, 4, 4, 2, -1, -3, 5, 5, 3, 1)
        for p in (1, 2, 3, 99):
            prices = [p] + [1]*5
            self.check_transfers(6, graph, prices, reserve)
            d, _, t = optimize(prices, reserve)
            self.assertEqual(d[-1], min(32 + 16*p, 36 + 14*p))
            _, count = search(graph, prices, "LLLLLL")
            self.assertEqual(count["LLLLLR"], {1: 4, 2: 5, 3: 1, 99: 1}[p])
            moves = tuple(script(t))
            states = game.replay(6, 3, moves)
            before = common + ((-2, -2, -1, -1, -4) if p == 1 else (-2, -4, -4, 2, -1, -3))
            self.assertEqual(moves, before + (6, 6) + tuple(-i for i in reversed(before)))
            self.assertEqual(states[18], "RRRRRL")
            self.assertEqual(states[len(before)], "LLRCRL" if p == 1 else "CRCLRL")
            self.assertEqual(states[len(moves)//2], "LLRCRC" if p == 1 else "CRCLRC")
            self.assertEqual((len(moves), Counter(map(abs, moves))[1]),
                             (48, 16) if p == 1 else (50, 14))
        self.assertEqual(game.trace("RCRCRC"), 1)
        self.assertNotIn("RCRCRC", graph)

    def test_seven_rows(self):
        def allowed(s):
            return reserve(s, 7)
        wiring = literal(7)
        graph = restrict(wiring, allowed)
        for p in (1, 2, 3, 99):
            prices = [1, 1, 1, 1, p, 1, 1]
            self.check_transfers(7, graph, prices, allowed)
            d, _, t = optimize(prices, allowed)
            self.assertEqual(d[-1], min(58 + 8*p, 62 + 6*p))
            _, count = search(graph, prices, "LLLLLLL")
            self.assertEqual(count["LLLLLLR"], {1: 1, 2: 5, 3: 4, 99: 4}[p])
            moves = tuple(script(t))
            states = game.replay(7, 3, moves)
            self.assertEqual(states[len(moves)//2], "RCRCLRC" if p <= 2 else "LLLRCRC")
            visits = Counter(map(abs, moves))
            self.assertEqual((len(moves), visits[5]), (66, 8) if p <= 2 else (68, 6))
        self.assertEqual(game.trace("LRCRCRC"), 1)
        self.assertNotIn("LRCRCRC", graph)

    def test_surcharge(self):
        self.assertEqual(costs([1]*12, 3),
                         [0, 2, 6, 12, 20, 30, 42, 58, 82, 118, 170, 242, 338])
        for k in range(1, 25):
            d = costs([1]*100, k)
            for n in range(1, 101):
                excess = d[n] - n*(n+1)
                missing = max(n-2*k, 0)
                self.assertEqual(excess, 2*sum(d[j]-j for j in range(1, missing+1)))
                if n <= 4*k:
                    self.assertEqual(excess, missing*(missing+1)*(2*missing+1)//3)


if __name__ == "__main__":
    for price in (1, 3):
        bill, _, table = optimize([price]+[1]*5, reserve)
        route = tuple(script(table))
        print(f"Row 1 price {price}, {len(route)} clicks, cost {bill[-1]}")
        print(" ".join(f"{move:+d}" for move in route))
