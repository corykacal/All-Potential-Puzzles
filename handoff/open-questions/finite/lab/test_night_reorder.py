"""Exact checks of the widest rearrangement between shortest Night Line solutions.

See research/travel/night_reorder.md. Widths come from all shortest paths in the
graph of positions of test_night_gap.py, not from the constructor.
"""
from collections import Counter, defaultdict
from itertools import combinations
import unittest

if __package__:
    from .night_reorder import best, difference, groups, length, pair, permits, script, window
    from .test_night_gap import Boards, rules
else:
    from night_reorder import best, difference, groups, length, pair, permits, script, window
    from test_night_gap import Boards, rules


def words(board, allowed):
    """All shortest solutions as tuples of signed rows."""
    n = board.n
    rows = board.layers(allowed, "L"*n, "L"*(n-1)+"R")
    found = [((), rows[0][0])]
    for row in rows[1:]:
        here, grown = set(row), []
        for word, place in found:
            for other in board.near[place]:
                if other in here:
                    i = next(k for k in range(n) if place[k] != other[k])
                    sign = 1 if "LCR".index(other[i]) > "LCR".index(place[i]) else -1
                    grown.append((word+(sign*(i+1),), other))
        found = grown
    return [word for word, _ in found]


def spread(found):
    """Least w such that rearrangements of at most w tiles connect equal inventories."""
    classes = defaultdict(list)
    for w in found:
        classes[tuple(sorted(Counter(w).items()))].append(w)
    worst = 0
    for group in classes.values():
        reach = [len(group[0])+1]*len(group)
        todo, near = set(range(1, len(group))), 0
        while todo:
            for k in todo:
                i, j = difference(group[near], group[k])
                reach[k] = min(reach[k], j-i)
            near = min(todo, key=lambda k: (reach[k], k))
            worst = max(worst, reach[near])
            todo.remove(near)
    return worst


def sorted_scripts(found):
    """Scripts in which no click of row 1 can trade places with the next click.

    Every other script reaches one of these by exchanging neighbors, so the spread of
    the whole list is at most the larger of 2 and the spread of this part.
    """
    table = set(found)
    return [w for w in found if not any(
        abs(w[k]) == 1 != abs(w[k+1]) and w[:k] + (w[k+1], w[k]) + w[k+2:] in table
        for k in range(len(w)-1))]


class NightReorder(unittest.TestCase):
    def test_numbers(self):
        self.assertEqual([best(n)[1] for n in range(8, 15)],
                         [144, 320, 672, 1402, 2874, 5870, 11886])
        for n in range(8, 60):
            r, w = best(n)
            k = n//2
            self.assertEqual(r, min(k+2, n-3))
            if n >= 9:
                self.assertEqual(w, 3*2**(n-2) + 6 - (51*2**k//16 if n % 2 == 0 else 35*2**k//8))
            for r in range(5, n-2):
                self.assertEqual(window(n, r), 3*2**(n-2) - 19*2**(n-r)//4 - 2**(r-1) + 6)

    def test_strips(self):
        """Both strips have the same tiles and differ on exactly the window."""
        for n in range(8, 15):
            for r in range(5, n-2):
                a, b = pair(n, r)
                i, j = difference(a, b)
                self.assertEqual((len(a), len(b), j-i), (length(n, r),)*2 + (window(n, r),))
                self.assertEqual(i, len(a)-j)
                self.assertEqual(Counter(a), Counter(b))
                one, two = frozenset({1, r}), frozenset({2, r-1})
                self.assertNotEqual(Counter(a), Counter(script(n, r, (one, one))))
                self.assertNotEqual(Counter(a), Counter(script(n, r, (two, two))))

    def test_family(self):
        """All shortest paths of the family, including waits."""
        for n in range(8, 11):
            board = Boards(n)
            for r in range(5, n-2):
                found = words(board, permits(groups(n, r)))
                self.assertEqual(len(found), 4**(2**(n-r-3)))
                self.assertEqual(len(found[0]), length(n, r))
                self.assertIn(tuple(pair(n, r)[0]), found)
                self.assertEqual(spread(found), window(n, r))

    def test_small_boards(self):
        """Through six rows at most two tiles."""
        for n in range(1, 7):
            board = Boards(n)
            for table in rules(n):
                found = words(board, table.__contains__)
                if len(found) <= 64:
                    self.assertLessEqual(spread(found), 2)

    def test_eight_rows(self):
        """Every rule on eight rows with a choice at row 7 and at least 144 clicks.

        Shortest solutions depend only on the sets parked at each crossing, apart from
        waits, which do not occur here beyond the click +1. See the note. The rule that
        attains 144 has four solutions and is checked in test_family.
        """
        board, seen, widest = Boards(8), 0, []

        def fits(t, a, top, peak):
            """May t be centered without changing the best sets of lower rows?"""
            for r in t:
                low = frozenset(i for i in t if i < r)
                v = sum(a[i] for i in low)
                if v > peak[r] or v == peak[r] and low not in top[r]:
                    return False
            return True

        def extend(m, a, d, top, peak):
            nonlocal seen
            if m == 9:
                if len(top[7]) > 1 and d >= 144:
                    table = {frozenset([i]) for i in range(1, 9)}
                    for row in range(1, 9):
                        for t in top[row]:
                            table |= {frozenset(c) for k in range(len(t)+2)
                                      for c in combinations(sorted(t | {row}), k)}
                    found = words(board, table.__contains__)
                    seen += 1
                    self.assertEqual(len(found[0]), d)
                    widest.append(max(2, spread(sorted_scripts(found))))
                return
            level = defaultdict(list)
            for k in range(4):
                for t in combinations(range(1, m-1), k):
                    if all(y-x > 1 for x, y in zip(t, t[1:])) and fits(t, a, top, peak):
                        level[sum(a[i] for i in t)].append(frozenset(t))
            for v, sets in level.items():
                price = 2*(1+d-v)
                for k in range(1, len(sets)+1):
                    for chosen in combinations(sets, k):
                        extend(m+1, {**a, m: price-d-1}, price, {**top, m: chosen}, {**peak, m: v})
        extend(1, {}, 0, {}, {})
        self.assertEqual(seen, 164)
        self.assertEqual((max(widest), widest.count(144)), (144, 1))


if __name__ == "__main__":
    unittest.main()
