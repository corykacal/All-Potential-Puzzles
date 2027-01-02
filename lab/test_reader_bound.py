"""Independent search and construction checks for research/travel/reader_bound.md."""
from functools import lru_cache
from itertools import combinations
import unittest


def layouts(n):
    """Asymmetric five-mark layouts modulo rotations and reversal."""
    for cuts in combinations(range(1, n), 4):
        g = tuple(y - x for x, y in zip((0,) + cuts, cuts + (n,)))
        if g[0] != min(g):
            continue
        transforms = [s[i:] + s[:i] for s in (g, g[::-1]) for i in range(5)]
        if g == min(transforms) and transforms.count(g) == 1:
            yield g


def contacts(g):
    marked = set()
    x = 0
    for d in g:
        marked.add(x)
        x += d
    return marked


def optimum(g):
    """Independent minimax. Only first visits can split the candidate settings."""
    n = sum(g)
    marks = contacts(g)
    wet = [sum(1 << (i + a*n) for a in range(2) for i in range(n)
               if (i + (1-2*a)*offset) % n in marks) for offset in range(n)]

    @lru_cache(None)
    def cost(rows, left, right, at_right):
        if rows.bit_count() <= 1:
            return right if at_right else left
        if left + right >= n-1:
            return n
        best = n
        p = right if at_right else -left
        for take_right in (at_right, not at_right):
            l = left + (not take_right)
            r = right + take_right
            u = r if take_right else -l
            v = rows & wet[u]
            step = abs(u-p)
            if step >= best:
                continue
            yes = cost(v, l, r, take_right)
            if step + yes < best:
                best = min(best, step + max(yes, cost(rows ^ v, l, r, take_right)))
        return best

    full = (1 << (2*n)) - 1
    return max(cost(mask, 0, 0, True) for mask in (wet[0], full ^ wet[0]))


def fixed(g):
    """Find the shortest distinguishing prefix of all oriented rotations."""
    n = sum(g)
    marked = contacts(g)
    strings = sorted(tuple((i + j*d) % n in marked for j in range(n))
                     for d in (-1, 1) for i in range(n))
    longest = max(next(k for k in range(n) if a[k] != b[k])
                  for a, b in zip(strings, strings[1:]))
    return min(n, 2*longest)


def fixed_by_gaps(g):
    """First unequal gap in each direction instead of bit-by-bit comparisons."""
    rotations = [v[i:] + v[:i] for v in (g, g[::-1]) for i in range(len(g))]

    def first(a, b):
        total = 0
        for x, y in zip(a, b):
            if x != y:
                return total + min(x, y)
            total += x
        raise ValueError("symmetric layout")

    q = max(first(a, b) + first(a[::-1], b[::-1]) for a, b in combinations(rotations, 2))
    return min(sum(g), 2*(max(max(g), q)-1))


def five(n):
    """Five gaps for the exact large-n adaptive optimum."""
    if n == 16:
        return 1, 3, 2, 4, 6
    h = (n+2)//3
    return 1, h-1, 2, n-2*h-2, h


def candidates(q):
    e = (q+1)//4
    case_two = (1, (q-e)//2, e, q//2, q-2)
    total = (2*q-1)//3
    b = (total-1)//2
    case_one = (1, (q-1)//2, total-b, b, q-2)
    return case_two, case_one


def preset(n):
    q = 8
    while True:
        g = max(candidates(q), key=sum)
        if sum(g) >= n:
            return g[:-1] + (g[-1] - (sum(g)-n),)
        q += 1


def many(n, k):
    s = (k+2)//3
    r = k-s
    first, extra = divmod(n - s*(s+1)//2 - r*(r-1)//2, r)
    large = iter(first+i+(i >= r-extra) for i in range(r))
    gaps = []
    for a in range(1, s+1):
        gaps.extend([a, next(large)])
        if a <= r-s:
            gaps.append(next(large))
    return tuple(gaps)


def five_sweep(t, first_right, h, p, q):
    """Choose forward and backward extents from the first mark."""
    if first_right(1) or t >= q:
        return 1, h-1
    if first_right(p) or t >= p:
        return p, h-p
    if first_right(q) or t:
        return q, h-q
    return h-1, 1


def many_sweep(t, first_right, small, large):
    if first_right(small) or t >= small:
        return small, large
    return large, small


class DialTests(unittest.TestCase):
    def test_small(self):
        rows = [(8, 8), (9, 9), (10, 10), (10, 11), (10, 12), (10, 12),
                (12, 14), (10, 14), (12, 14)]
        for n, target in enumerate(rows, 8):
            gs = tuple(layouts(n))
            self.assertEqual((min(map(optimum, gs)), min(map(fixed, gs))), target)
            for g in gs:
                self.assertEqual(fixed_by_gaps(g), fixed(g))
        self.assertFalse(list(layouts(7)))

    def test_equal_case(self):
        for h in range(5, 8):
            for g in layouts(3*h):
                expected = g[0] == 1 and g[1] == h-1 and g[-1] == h and len(set(g)) == 5
                self.assertEqual(optimum(g) == 2*h, expected, g)
                if expected:
                    self.assertEqual(fixed(g), 3*h)

    def replay(self, g, policy, span):
        n = sum(g)
        marks = contacts(g)
        paths = set()
        for sign in (1, -1):
            for start in range(n):
                def hit(offset):
                    return (start + sign*offset) % n in marks

                t = next(i for i in range(n) if hit(i))
                right, left = policy(t, lambda d: any(hit(t+j) for j in range(1, d+1)))
                self.assertGreaterEqual(left, t)
                route = [0]
                for destination in (t+right, t-left, 0):
                    while route[-1] != destination:
                        route.append(route[-1] + (1 if route[-1] < destination else -1))
                self.assertEqual(len(route)-1, 2*span)
                paths.add(tuple(map(hit, route)))
        self.assertEqual(len(paths), 2*n)

    def test_adaptive(self):
        for h in range(5, 15):
            for b in range(2, h-2):
                for c in range(2, h-b+1):
                    if b == c:
                        continue
                    p, q = sorted((b, c))
                    self.replay((1, h-1, b, c, h),
                                lambda t, f: five_sweep(t, f, h, p, q), h)
        for n in range(15, 37):
            self.assertEqual(sum(five(n)), n)
            self.assertEqual(optimum(five(n)), 2*((n+2)//3))

    def test_preset(self):
        for n in range(15, 91):
            g = preset(n)
            self.assertEqual(sum(g), n)
            self.assertEqual(len(set(g)), 5)
            self.assertEqual(fixed(g), 2 * next(
                q-1 for q in range(8, n) if max(map(sum, candidates(q))) >= n))
        for n in range(15, 23):
            self.assertEqual(fixed(preset(n)), min(map(fixed, layouts(n))))

    def test_normalized_limit(self):
        # Multiply the five-mark limit by six to stay in the integers.
        x = (0, 3, 2, 2, 6)
        self.assertEqual(sum(x), 13)
        ordered = []
        for j, d in enumerate(x):
            self.assertLessEqual(d + 2*min(x[j-1], x[(j+1) % 5]), 6)
            ordered.extend([(x[j-1], d), (d, x[j-1])])
        for (a, b), (c, d) in combinations(ordered, 2):
            self.assertLessEqual(min(a, c) + min(b, d), 6)

    def test_ninety_sites(self):
        a, p = five(90), preset(90)
        self.assertEqual(a, (1, 29, 2, 28, 30))
        self.assertEqual(p, (1, 21, 15, 13, 40))
        self.assertEqual((optimum(a), fixed(a), fixed(p)), (60, 90, 84))

    def test_more_marks(self):
        for k in range(5, 14):
            for n in (2*k*k, 2*k*k+1, 2*k*k+7):
                g = many(n, k)
                self.assertEqual((sum(g), len(set(g))), (n, k))
                s = (k+2)//3
                self.replay(g, lambda t, f: many_sweep(t, f, s, max(g)), s+max(g))


if __name__ == "__main__":
    unittest.main()
