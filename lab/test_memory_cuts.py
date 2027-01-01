"""The Seventh Junction. Run with -B, optionally --full for the binary census.

Each 4 by 4 sheet has bit (4*row + column) set for a required connection.
Four-element subsets are bit masks in port order 00, 01, 10, 11.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import sys
import unittest


PORTS = range(4)
SETS = range(1, 16)
STAR = (1, 2, 4, 8)
BASIS = (5, 10, 12)


def pack(rows):
    return sum(x << (4*i) for i, x in enumerate(rows))


def rows(m):
    return tuple((m >> (4*i)) & 15 for i in PORTS)


def transpose(m):
    return sum((m >> (4*i+j) & 1) << (4*j+i) for i in PORTS for j in PORTS)


SHEETS = (pack((0, 0, 12, 12)), pack((5, 10, 5, 14)))


def generated(basis, disjoint=False):
    closure = {0}
    for a in basis:
        closure |= {s | a for s in closure if not disjoint or not s & a}
    return closure


def profiles(sheets):
    return frozenset(x for m in sheets for x in rows(m))


TRIPLES = [(b, generated(b)) for b in combinations(SETS, 3)]


@cache
def bases(target):
    return [b for b, g in TRIPLES if target <= g]


def products(left, right):
    return [pack(y if x & (1 << i) else 0 for i in PORTS)
            for x in left for y in right]


def attainable(m, rectangles):
    covered = 0
    for r in rectangles:
        if not r & ~m:
            covered |= r
    return m == covered


def shortest_wirings(m, rectangles):
    """For each union, retain the least number of links and count the minima."""
    best = {0: (0, 1)}
    for r in rectangles:
        if r & ~m:
            continue
        for covered, (cost, ways) in list(best.items()):
            target = covered | r
            old, count = best.get(target, (100, 0))
            if cost + 1 < old:
                best[target] = (cost+1, ways)
            elif cost + 1 == old:
                best[target] = (old, ways+count)
    return best[m]


def layouts(sheets):
    counts = Counter()
    for left in bases(profiles(tuple(map(transpose, sheets)))):
        for right in combinations(SETS, 4):
            rectangles = products(left, right)
            if all(attainable(m, rectangles) for m in sheets):
                cost = sum(s.bit_count() for s in left + right)
                ways = 1
                for m in sheets:
                    best, n = shortest_wirings(m, rectangles)
                    cost += best
                    ways *= n
                counts[cost] += ways
    return counts


def essential(v):
    """No entry is the union of smaller entries, including the empty union."""
    if len(set(v)) != 4:
        return False
    for x in v:
        union = 0
        for y in v:
            if x != y and not y & ~x:
                union |= y
        if union == x:
            return False
    return True


def templates():
    result = set()
    for ids in combinations(range(1, 8), 4):
        if essential(ids):
            # Permute the three generators and the four ports.
            support = [sum(1 << i for i, mask in enumerate(ids) if mask & bit)
                       for bit in (1, 2, 4)]
            result.add(min(tuple(sorted(relabel(x, p) for x in support))
                           for p in permutations(PORTS)))
    return sorted(result)


def relabel(mask, p):
    return sum(((mask >> source) & 1) << i for i, source in enumerate(p))


def joined(m, n):
    return tuple(a | b << 4 for a, b in zip(rows(m), rows(n)))


def conflicts():
    """Generate every conflict up to independent port relabelings."""
    for left, right in product(templates(), repeat=2):
        a, b = generated(left), generated(right)
        possible = []
        for columns in product(a, repeat=4):
            m = transpose(pack(columns))
            if set(rows(m)) <= b:
                possible.append(m)
        for m, n in combinations(possible, 2):
            if not essential(joined(m, n)):
                continue
            mt, nt = transpose(m), transpose(n)
            if not essential(joined(mt, nt)):
                continue
            # Try every dictionary. An alternative to the generating pair
            # could still give an exact wiring.
            for l, r in product(bases(profiles((mt, nt))), bases(profiles((m, n)))):
                rects = products(l, r)
                if attainable(m, rects) and attainable(n, rects):
                    break
            else:
                yield tuple(sorted((m, n)))


def orbit(sheets):
    """Keep sheets sorted. Swapping the two distinct sheets doubles the count."""
    out = set()
    for pair in (sheets, tuple(map(transpose, sheets))):
        for p in permutations(PORTS):
            pair_rows = [[relabel(x, p) for x in rows(m)] for m in pair]
            for q in permutations(PORTS):
                out.add(tuple(sorted(pack(r[i] for i in q) for r in pair_rows)))
    return out


def census():
    pending = set(conflicts())
    labeled, classes = Counter(), Counter()
    while pending:
        pair = pending.pop()
        words = sum(x.bit_count() for x in pair)
        images = orbit(pair)
        pending.difference_update(images)
        labeled[words] += 2 * len(images)
        classes[words] += 1
    return labeled, classes


def restricted_widths(words):
    """Only derivatives drawn from the actual child factors or zero."""
    factors = {1}
    widths = [1]
    for i in range(1, 6):
        children = factors | {0}
        candidates = {a | (b << (1 << (i-1)))
                      for a, b in product(children, repeat=2)} - {0}
        factors = {sum(1 << (x & ((1 << i)-1)) for x in words if x >> i == prefix)
                   for prefix in {x >> i for x in words}}
        widths.append(next(k for k in range(1, len(factors)+1)
                           if any(factors <= generated(c)
                                  for c in combinations(candidates, k))))
    return widths[::-1]


class JunctionTests(unittest.TestCase):
    def test_tables(self):
        for x, y, z, u, v in product(range(2), repeat=5):
            wanted = (x and u) if not z else (y == v or (x and y and u))
            self.assertEqual(SHEETS[z] >> (4*(2*x+y)+2*u+v) & 1, wanted)
        self.assertEqual(sum(m.bit_count() for m in SHEETS), 13)
        for pair in (SHEETS, tuple(map(transpose, SHEETS))):
            target = profiles(pair)
            self.assertFalse(any(target <= generated(b) for b in combinations(SETS, 2)))
            self.assertEqual(bases(target), [BASIS])
            self.assertFalse(target <= generated(BASIS, disjoint=True))
            self.assertEqual(layouts(pair), {17: 6})

    def test_missing_crossing(self):
        for z, sheet in enumerate(SHEETS):
            covered = 0
            for rect in products(BASIS, BASIS):
                if not rect & ~sheet:
                    covered |= rect
            self.assertEqual(covered ^ sheet, z << 14)
        # Printed wiring. Each tuple gives (left contact mask, right port).
        for sheet, wires in zip(SHEETS, (((12, 2), (12, 3)),
                                        ((5, 0), (5, 2), (10, 1), (10, 3), (12, 2)))):
            connection = 0
            for l, j in wires:
                connection |= products((l,), (STAR[j],))[0]
            self.assertEqual(connection, sheet)

    def test_reversible_rails(self):
        # A port at each end is allowed to be an intermediate stop.
        for z, sheet in enumerate(SHEETS):
            edges = [(i, 4+j) for i in PORTS for j in range(3) if BASIS[j] >> i & 1]
            edges += [(7+i, 11+i) for i in PORTS]
            edges += ([(4, 7), (4, 9), (5, 8), (5, 10), (6, 9)] if z
                      else [(6, 9), (6, 10)])
            for entrance in PORTS:
                queue, dist = [entrance], {entrance: 0}
                for node in queue:
                    for u, v in edges:
                        if node in (u, v):
                            nxt = v if u == node else u
                            if nxt not in dist:
                                queue.append(nxt)
                                dist[nxt] = dist[node]+1
                for j in PORTS:
                    required = bool(sheet >> (4*entrance+j) & 1)
                    self.assertEqual(dist.get(11+j) == 3, required)
                    if not required:
                        self.assertGreaterEqual(dist.get(11+j, 100), 5)
                if z and entrance == 1:
                    self.assertEqual(dist[13], 5)

    def test_restricted_children(self):
        # Explicit smaller automaton. Guess exit s after the first two
        # letters, carry it across plate 0, then check its two bits.
        allowed = ((1,), (2,), (0, 1), (0, 2))
        words = {8*p+s for p in PORTS for s in allowed[p]}
        self.assertEqual(restricted_widths(words), [1, 2, 4, 3, 2, 1])
        edges = [
            [(0, 0, 0), (0, 1, 1)],
            [(0, 0, 1), (0, 1, 2), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 2)],
            [(0, 0, 0), (1, 0, 1), (2, 0, 2)],
            [(0, 0, 0), (1, 0, 1), (2, 1, 0)],
            [(0, 0, 0), (1, 1, 0)],
        ]
        paths = {(0, 0)}
        widths = [1]
        for layer in edges:
            paths = {(2*w + bit, v) for w, q in paths for u, bit, v in layer if q == u}
            widths.append(len({v for w, v in paths}))
        self.assertEqual(widths, [1, 2, 3, 3, 2, 1])
        self.assertEqual(paths, {(w, 0) for w in words})
        self.assertTrue(essential([2, 4, 3, 5]))
        self.assertEqual(len(words), 6)

    def test_census(self):
        self.assertEqual(len(templates()), 2)
        self.assertEqual(2 * len(orbit(SHEETS)), 1152)
        if FULL:
            labeled, classes = census()
            self.assertEqual((min(labeled), labeled[13], sum(labeled.values())),
                             (13, 1152, 205056))
            self.assertEqual((classes[13], sum(classes.values())), (1, 107))


FULL = False
if __name__ == "__main__":
    if "--full" in sys.argv:
        sys.argv.remove("--full")
        FULL = True
    unittest.main()
