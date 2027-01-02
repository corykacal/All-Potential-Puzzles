"""Exact optimal-script counts and local rewrites for research/travel/night_count.md."""
import unittest
from collections import Counter, deque
from itertools import permutations
from math import comb
from random import Random

if __package__:
    from . import test_night_three as model
else:
    import test_night_three as model


def schedules(k, gap):
    """Count release schedules F(k-1, gap, 0) with suffix sums."""
    # At l=0 all remaining lower rows are packed. No choices.
    f = [1]*(min(gap, 2*k)+1)
    for length in range(1, k):
        top = min(gap, 2*(k-length))
        f = f[:top+1]
        if length % 2:
            if top:
                f[0] += f[1]
        else:
            for j in range(top-1, -1, -1):
                f[j] += f[j+1]
    return f[0]


def counts(n, k):
    """Number of shortest scripts at every size up to n. Output may be huge."""
    if n < 0 or k < 1:
        raise ValueError("nonnegative size and positive washer supply required")
    h = 2*k
    z = [1]*(min(h, n)+1)
    prev = 1
    for m in range(h+1, n+1):
        f = schedules(k, m-h)
        z.append(z[-1] * (prev*f*z[m-h])**2)
        prev = f
    return z


def window(n, k):
    """Smallest click window connecting every optimum, zero for a unique script."""
    t = min(n-2*k, 2*k-4)
    if k == 1 or n <= 2*k:
        return 0
    return 2 if t < 2 else t+2


def entropy_bound(k, upper):
    """Rational bound on limiting bits per click. Use only for k >= 2."""
    scale = 1 << 24
    lo, hi = 0, scale
    while hi-lo > 1:
        mid = (hi+lo)//2
        if 2*mid**(2*k) < (scale-mid)*scale**(2*k-1):
            lo = mid
        else:
            hi = mid
    x, q = (scale-lo, hi) if upper else (scale-hi, lo)
    precision = 8 if upper and k >= 20 else 4096
    logs = []
    for r in range(1, max(1, 2*k-4)+1):
        size = comb(k-1+r, r) if upper and k >= 20 else schedules(k, r)
        logs.append((size**precision).bit_length() - int(not upper))
    # x^2 * [x log f_1 + q x log f_2 + ... + q^(L-1) log f_L].
    total, denom = logs[-1]*scale, scale
    for a in reversed(logs[:-1]):
        total = q*total + a*x*denom
        denom *= scale
    return total*x*x, denom*precision*scale**2


def finite_rates(k):
    """Integer enclosures (low, high, denominator) for bits per click.

    Row zero is an initialization only. Also return scaled log bounds
    for f_h, needed to certify all sizes beyond this finite calculation.
    """
    h = 2*k
    exact = k < 44
    p = 2048 if exact else 8
    logs = [(0, 0)]
    for r in range(1, h+1):
        size = schedules(k, r) if exact else comb(k+r-1, r)
        bits = (size**p).bit_length()
        logs.append((bits-1 if exact else 0, bits))
    rows = [(0, 0, 0)]
    for n in range(1, 54+3*h+1):
        r = max(0, n-h)
        low, high, den = rows[-1]
        before_low, before_high, before_den = rows[r]
        a, b = logs[min(h, r)]
        c, d = logs[min(h, max(0, r-1))]
        rows.append((low + 2*(before_low+a+c), high + 2*(before_high+b+d),
                     den + 2*(before_den+p*min(n, h))))
    return rows, logs[h], p


EMPTY = frozenset()


class Transfers:
    """Filter globally optimal transfers by extra center reservations.

    Prices should be positive exact numbers. The permission function must
    accept singleton sets and be closed under taking subsets.
    """
    def __init__(self, prices, allowed, regular=False):
        if any(c <= 0 for c in prices):
            raise ValueError("counting requires positive prices")
        self.n, self.allowed, self.regular = len(prices), allowed, regular
        self.d, self.a, _ = model.optimize(prices, allowed)
        self.cache = {}
        self.choices, self.best = [()], [EMPTY]
        for m in range(1, len(prices)+1):
            def visit(i, group):
                yield group
                for j in range(i, m-1):
                    if allowed(group | {j, m}):
                        yield from visit(j+2, group | {j})
            options = tuple(visit(1, EMPTY))
            self.choices.append(options)
            peak = max(map(self.value, options))
            self.best.append(frozenset(t for t in options if self.value(t) == peak))

    def value(self, subset):
        return sum(self.a[i] for i in subset)

    def count(self, m, a=EMPTY, b=EMPTY, held=EMPTY):
        """Number of optimal transfers X_a -> Y_b compatible with held."""
        key = m, a, b, held
        if key not in self.cache:
            self.cache[key] = self._compute(*key)
        return self.cache[key]

    def _compute(self, m, a, b, held):
        if not self.allowed(a | held) or not self.allowed(b | held):
            return 0
        if m == 0:
            return 1
        if m == 1:
            return int(self.allowed(held | {1}))
        if m not in a:
            return sum(self.count(m-1, a, t, held)*self.count(m-1, b, t, held)
                       for t in self.best[m] if self.allowed(t | held | {m}))
        result = 0
        for t in self.choices[m]:
            if self.allowed(t | held | {m}):
                ways = self.wait(m, a-{m}, t, held)
                if ways:
                    result += ways*self.count(m-1, b, t, held)
        return result

    def wait(self, m, u, t, held):
        """Tight growth with m held in C and the other parked sets changing."""
        if u == t:
            return 1
        if self.value(t) <= self.value(u):
            return 0
        if t == u | {1}:
            return 1
        if self.regular:
            return 0
        i = max(u | t)
        if i not in u or i not in t:
            return 0
        return self.grow(u-{i}, t-{i}, held | {i, m})

    def grow(self, a, b, held):
        """Tight X_a -> X_b. Arguments have already passed the endpoints test."""
        if a == b:
            return 1
        if self.value(b) <= self.value(a):
            return 0
        j = max(a | b)
        if j not in b:
            return 0
        if j in a:
            return self.wait(j, a-{j}, b-{j}, held)
        if b-{j} not in self.best[j]:
            return 0
        return self.count(j-1, a, b-{j}, held)


def shortest(wiring, n, k, left=EMPTY, right=EMPTY):
    """Independent enumeration via Dijkstra on the actual circuit wiring."""
    graph = model.restrict(wiring, lambda a: len(a) <= k)
    start = model.position(n, left)
    goal = model.position(n, right, True)
    dist, _ = model.search(graph, [1]*n, goal)

    def walk(v, prefix):
        if v == goal:
            yield prefix
        else:
            for w, i in graph[v]:
                if dist[w] == dist[v]-1:
                    sign = 1 if "LCR".index(w[i]) > "LCR".index(v[i]) else -1
                    yield from walk(w, prefix+(sign*(i+1),))
    return tuple(walk(start, ()))


def components(words, span):
    """Partition by transitive closure of replacements of at most span clicks."""
    roots = list(range(len(words)))

    def head(x):
        while x != roots[x]:
            roots[x] = roots[roots[x]]
            x = roots[x]
        return x

    for i in range(len(words[0])-span+1):
        seen = {}
        for index, word in enumerate(words):
            other = seen.setdefault((word[:i], word[i+span:]), index)
            roots[head(index)] = head(other)
    return sorted(Counter(head(j) for j in range(len(words))).values())


def shortest_dag(n, k):
    """Only the positions and predecessor edges on a shortest home script."""
    start, end = "L"*n, "L"*(n-1)+"R"
    dist, pred, todo = {start: 0}, {start: []}, deque([start])
    while todo:
        v = todo.popleft()
        if v == end:
            break
        for i, c in enumerate(v):
            if c != "C" and i and v[i-1] != "R":
                continue
            for letter in ("LR" if c == "C" else "C"):
                w = v[:i] + letter + v[i+1:]
                if w not in dist:
                    if w.count("C") > k or not model.game.single(w):
                        continue
                    dist[w], pred[w] = dist[v]+1, []
                    todo.append(w)
                if dist[w] == dist[v]+1:
                    pred[w].append(v)
    order, seen = [end], {end}
    for v in order:
        for u in pred[v]:
            if u not in seen:
                seen.add(u)
                order.append(u)
    return [(v, pred[v]) for v in reversed(order)]


def prefix_components(dag, span):
    """Count rewrite classes by propagating recent ancestor classes."""
    classes = {dag[0][0]: [(1, [{0}])]}
    serial = 0
    for v, pred in dag[1:]:
        # First carry every predecessor class forward by one click.
        options = [c for u in pred for c in classes[u]]
        groups = []
        for i, (_, history) in enumerate(options):
            # A final frame can join options sharing a prefix class
            # span steps back, or sharing the start on shorter prefixes.
            ids, members = history[-1].copy(), [i]
            keep = []
            for old_ids, old_members in groups:
                if ids.isdisjoint(old_ids):
                    keep.append((old_ids, old_members))
                else:
                    ids.update(old_ids)
                    members.extend(old_members)
            groups = keep + [(ids, members)]
        classes[v] = []
        for _, members in groups:
            serial += 1
            path_count = sum(options[i][0] for i in members)
            recent = zip(*(options[i][1][:span-1] for i in members))
            history = [{serial}] + [set.union(*level) for level in recent]
            classes[v].append((path_count, history))
    return sorted(size for size, _ in classes[dag[-1][0]])


class TestNightCount(unittest.TestCase):
    def test_entropy(self):
        for k in range(2, 160):
            num, den = entropy_bound(k, upper=(k != 4))
            if k == 4:
                self.assertGreater(1000*num, 156*den)
            else:
                self.assertLess(1000*num, 156*den)

    def test_finite_entropy(self):
        small = {}
        for k in range(2, 160):
            h = 2*k
            rows, (tail_low, tail_high), p = finite_rates(k)
            if k <= 26:
                small[k] = rows[:54]
            # The last h inequalities propagate indefinitely by the recurrence.
            if k == 4:
                self.assertTrue(all(1000*lo > 156*den for lo, _, den in rows[54:]))
                self.assertLess(312*h*p, 4000*tail_low)
            else:
                margin = [156*den - 1000*hi for _, hi, den in rows[54:]]
                self.assertGreater(min(margin), 0, k)
                self.assertGreaterEqual(min(margin[-h:]), 2000*tail_high, k)

        # All remaining supplies have Z_n = 1 for n <= 53.
        changes = [(5, 2), (8, 3), (11, 4), (14, 5), (17, 6), (20, 7), (23, 8),
                   (26, 9), (28, 10), (31, 11), (33, 6), (34, 12), (36, 13),
                   (38, 7), (40, 14), (42, 8), (46, 6), (49, 9), (50, 4), (51, 5)]
        for n in range(5, 54):
            _, winner = max(pair for pair in changes if pair[0] <= n)
            lo, _, den = small[winner][n]
            self.assertGreater(lo, 0)
            for k, rows in small.items():
                if k != winner:
                    _, hi, other = rows[n]
                    self.assertGreater(lo*other, hi*den, (n, winner, k))

        # Large-supply analytic bound and its integer constants.
        self.assertLess(16**10, 2*15**10)
        loss = sum(16000*r - 312*r*r for r in range(1, 52))
        self.assertEqual(loss, 7011888)
        self.assertGreater(424*160**2 - 6000*160, loss)

    def check(self, wiring, allowed, prices, regular=False, full=True):
        n = len(prices)
        solver = Transfers(prices, allowed, regular)
        graph = model.restrict(wiring, allowed, regular)
        parked = {model.centers(s) for s in graph} if full else {EMPTY}
        for a in parked:
            x = model.position(n, a)
            _, ways = model.search(graph, prices, x)
            for b in parked:
                if n not in b:
                    y = model.position(n, b, True)
                    self.assertEqual(solver.count(n, a, b), ways[y], (x, y, prices))

    def test_arbitrary_permissions(self):
        for n in range(1, 7):
            wiring = model.literal(n)
            for table in model.families(n):
                self.check(wiring, table.__contains__, [1]*n, full=n < 6)
        wiring = model.literal(6)
        for p in (1, 2, 3):
            prices = [p, 1, 1, 1, 1, 1]
            self.check(wiring, model.reserve, prices)
            engine = Transfers(prices, model.reserve)
            self.assertEqual(engine.count(6), {1: 4, 2: 5, 3: 1}[p])

    def test_interchangeable(self):
        for n in range(1, 9):
            wiring = model.literal(n)
            for k in range(1, (n+1)//2+1):
                allow = lambda a: len(a) <= k
                self.check(wiring, allow, [1]*n)
                self.check(wiring, allow, list(range(n, 0, -1)), regular=True)
                solver = Transfers([1]*n, allow)
                self.assertEqual(solver.count(n), counts(n, k)[-1])

    def test_restricted_waits(self):
        # Crossing row 1 with 4 and 7 reserved is impossible, even though
        # both end settings have legal center sets.
        def allow(a):
            return not ({1, 4} <= a or {1, 6} <= a or {2, 6} <= a)

        solver = Transfers([3, 3, 1, 3, 2, 1, 3], allow)
        self.assertEqual(solver.count(1, held=frozenset((4, 7))), 0)
        self.assertEqual(solver.count(7, frozenset((4, 7)), frozenset((1, 3, 5))), 1)
        random = Random(246)
        for n in (7, 8):
            graph = model.literal(n)
            choices = sorted({tuple(sorted(s)) for s in graph[0].values() if len(s) > 1})
            for _ in range(6):
                banned = [frozenset(s) for s in random.sample(choices, n//2)]
                prices = [random.randrange(1, 4) for _ in range(n)]
                self.check(graph, lambda a: not any(s <= a for s in banned), prices)

    def test_larger(self):
        for k in range(1, 7):
            n = 16
            solver = Transfers([1]*n, lambda a: len(a) <= k)
            for m, count in enumerate(counts(n, k)):
                self.assertEqual(solver.count(m), count, (k, m))
        self.assertEqual(counts(10, 3)[7:], [9, 1296, 331776, 84934656])
        self.assertEqual(Transfers([1]*8, lambda a: len(a) <= 3, True).count(8), 729)

    def test_windows(self):
        for n, k in ((5, 2), (6, 2), (7, 2), (7, 3), (8, 3)):
            words = shortest(model.literal(n), n, k)
            self.assertEqual(len(words), counts(n, k)[-1])
            span = window(n, k)
            self.assertEqual(components(words, span), [len(words)])
            self.assertGreater(len(components(words, span-1)), 1)
            if (n, k) == (8, 3):
                self.assertEqual(components(words, 2), [81, 243, 243, 729])
                self.assertEqual(components(words, 3), [81, 243, 243, 729])

    def test_large_windows(self):
        for n, k, width, below in ((8, 3, 4, 4), (11, 4, 5, 4), (12, 4, 6, 4),
                                   (13, 4, 6, 64), (14, 5, 6, 4)):
            dag = shortest_dag(n, k)
            total = counts(n, k)[-1]
            self.assertEqual(window(n, k), width)
            self.assertEqual(prefix_components(dag, width), [total])
            sizes = prefix_components(dag, width-1)
            self.assertEqual((len(sizes), sum(sizes)), (below, total))
            if n == 8:
                self.assertEqual(sizes, [81, 243, 243, 729])
            if n == 12:
                self.assertEqual((len(dag), total), (323, 135895449600))
                self.assertEqual(sizes, [5435817984, 21743271936, 21743271936, 86973087744])

    def test_five_tiles(self):
        graph = model.restrict(model.literal(6), lambda a: len(a) <= 3)
        winners = set()
        for row in set(permutations((6, 4, 1, 1, 2))):
            v = "LLRCRC"
            for move in row:
                try:
                    w = model.game.step(v, move)
                except ValueError:
                    break
                if (w, move-1) not in graph[v]:
                    break
                v = w
            else:
                self.assertEqual(v, "RCRRRR")
                winners.add(row)
        self.assertEqual(winners, {(6,4,1,1,2), (6,1,4,1,2), (1,6,4,1,2), (1,1,2,6,4)})
        self.assertEqual(components(tuple(winners), 3), [1, 3])
        self.assertEqual(components(tuple(winners), 4), [4])

    def test_hand(self):
        for k in (3, 4):
            n = 2*k
            words = shortest(model.literal(n), n, k, {n-2, n}, set(range(1, n, 2)))
            self.assertEqual(len(words), n-2)
            self.assertEqual(components(words, n-2), [n-2])
            self.assertGreater(len(components(words, n-3)), 1)
            if n == 6:
                self.assertEqual(set(words), {
                    prefix + (2, -1, -3, -5)
                    for prefix in ((6, 4, 1, 1, 2), (6, 1, 4, 1, 2),
                                   (1, 6, 4, 1, 2), (1, 1, 2, 6, 4))})


if __name__ == "__main__":
    unittest.main()
