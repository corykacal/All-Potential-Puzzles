"""Exact checks of the largest edit between shortest Night Line solutions.

See research/travel/night_gap.md. Widths come from shortest paths in the explicit graph
of positions. They use neither the constructor nor the transfer recurrence.
"""
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path
from random import Random
import unittest

if __package__:
    from . import hand_trial as game
    from .night_gap import attains, difference, groups, length, permits, replay, scripts, widest
else:
    import hand_trial as game
    from night_gap import attains, difference, groups, length, permits, replay, scripts, widest


def legal_words(n):
    """All legal boards, built row by row with the marked run rule."""
    # State: last letter, parity of the open run, whether that run is the initial one.
    table = [("", "", 0, True)]
    for _ in range(n):
        grown = []
        for word, last, odd, first in table:
            if last == "R":
                grown.append((word+"C", "C", odd ^ 1, first))
                if first or not odd:        # the R stays unmarked and closes its run
                    grown += [(word+x, x, 0, False) for x in "LR"]
            else:
                grown += [(word+x, x, odd, first) for x in "LR"]
                if not word:
                    grown.append(("C", "C", 0, True))
        table = grown
    return {w for w, last, odd, first in table if first or not odd}


class Boards:
    """The graph of legal boards on n rows, before any permission is imposed."""
    def __init__(self, n):
        self.n, words = n, legal_words(n)
        self.centers = {w: frozenset(i for i, x in enumerate(w, 1) if x == "C") for w in words}
        self.near = {w: [] for w in words}
        for w in words:
            for i, x in enumerate(w):
                for y in ("LR" if x == "C" else "C"):
                    v = w[:i]+y+w[i+1:]
                    if v in words:
                        self.near[w].append(v)

    def distances(self, allowed, start):
        dist, queue = {start: 0}, deque([start])
        while queue:
            v = queue.popleft()
            for w in self.near[v]:
                if w not in dist and allowed(self.centers[w]):
                    dist[w] = dist[v]+1
                    queue.append(w)
        return dist

    def layers(self, allowed, start, goal):
        """Positions on shortest routes, grouped by time."""
        dist = self.distances(allowed, goal)
        rows = [[start]]
        for left in range(dist[start]-1, -1, -1):
            rows.append(sorted({w for v in rows[-1] for w in self.near[v]
                                if dist.get(w) == left}))
        return rows

    def width(self, allowed, start=None, goal=None):
        """Least maximum edit connecting all shortest routes, in clicks.

        A moment with a single possible board splits the routes into independent blocks.
        """
        rows = self.layers(allowed, start or "L"*self.n, goal or "L"*(self.n-1)+"R")
        best, last = 0, 0
        for t, row in enumerate(rows):
            if len(row) == 1:
                if t > last+1:
                    best = max(best, self.block(rows[last:t+1]))
                last = t
        return best

    def routes(self, rows):
        paths = [rows[0]]
        for row in rows[1:]:
            here = set(row)
            paths = [p+[w] for p in paths for w in self.near[p[-1]] if w in here]
        return paths

    def block(self, rows):
        paths = self.routes(rows)
        # Single linkage, where two routes are as far apart as their differing interval.
        reach = [len(rows)]*len(paths)
        todo, near, best = set(range(1, len(paths))), 0, 0
        while todo:
            for k in todo:
                spots = [i for i, (x, y) in enumerate(zip(paths[near], paths[k])) if x != y]
                reach[k] = min(reach[k], spots[-1]-spots[0]+2)
            near = min(todo, key=lambda k: (reach[k], k))
            best = max(best, reach[near])
            todo.remove(near)
        return best


def centered(n, cap=99):
    """All sets of at least two rows that can be centered together."""
    return sorted((frozenset(s) for k in range(2, min(cap, (n+1)//2)+1)
                   for s in combinations(range(1, n+1), k)
                   if all(j-i > 1 for i, j in zip(s, s[1:]))), key=lambda s: (len(s), sorted(s)))


def rules(n, cap=99):
    """Every hereditary rule with all single rows, as a set of permitted sets."""
    options = centered(n, cap)
    small = frozenset([frozenset()] + [frozenset([i]) for i in range(1, n+1)])

    def extend(i, table):
        if i == len(options):
            yield table
            return
        yield from extend(i+1, table)
        s = options[i]
        if all(s-{j} in table for j in s):
            yield from extend(i+1, table | {s})
    yield from extend(0, small)


def values(n, table):
    """Home minima D, row values a and the sets of maximizers, by the transfer recurrence."""
    d, a, tops = [0], [0], [None]
    for m in range(1, n+1):
        score = {s-{m}: sum(a[i] for i in s if i != m) for s in table if s and max(s) == m}
        peak = max(score.values())
        d.append(2*(1+d[-1]-peak))
        a.append(d[-1]-d[-2]-1)
        tops.append(frozenset(t for t, v in score.items() if v == peak))
    return d, a, tops


def parked(n, rows, right=False):
    word = ["L"]*n
    for i in rows:
        word[i-1] = "C"
        if i > 1:
            word[i-2] = "R"
    if right:
        word[-1] = "R"
    return "".join(word)


def below(sets):
    """All subsets of the given sets."""
    return {frozenset(c) for s in sets for k in range(len(s)+1) for c in combinations(sorted(s), k)}


class NightGap(unittest.TestCase):
    def test_track(self):
        for n in range(1, 8):
            words = {w for w in map("".join, product("LCR", repeat=n)) if game.trace(w) == 1}
            self.assertEqual(legal_words(n), words)

    def test_two_solutions(self):
        for n in range(7, 11):
            board = Boards(n)
            for share in range(2, n-4):
                allowed = permits(groups(n, share))
                self.assertTrue(attains(n, allowed))
                a, b = scripts(n, share)
                i, j = difference(a, b)
                self.assertEqual((len(a), i+j, j-i), (length(n, share),)*2 + (2**(n-3),))
                one, two = list(replay(n, a)), list(replay(n, b))
                rows = board.layers(allowed, "L"*n, "L"*(n-1)+"R")
                self.assertEqual(rows, [sorted({x, y}) for x, y in zip(one, two)])
                self.assertFalse(set(one[i+1:j]) & set(two[i+1:j]))
                self.assertEqual(board.width(allowed), widest(n))

    def test_long_boards(self):
        for n in range(11, 15):
            for share in (2, n-5):
                table = groups(n, share)
                allowed = permits(table)
                pair = scripts(n, share)
                i, j = difference(*pair)
                self.assertEqual((j-i, len(pair[0])), (2**(n-3), length(n, share)))
                for word in pair:
                    for state in replay(n, word):
                        self.assertTrue(game.single(state))
                        self.assertTrue(allowed(frozenset(k for k, x in enumerate(state, 1)
                                                          if x == "C")))
                    self.assertEqual(state, "L"*(n-1)+"R")
        for n in range(7, 60):
            for share in range(2, n-4):
                full = below(groups(n, share)) | {frozenset([i]) for i in range(1, n+1)}
                d, _, tops = values(n, full)
                self.assertEqual(d[n], length(n, share))
                self.assertEqual(tops[n], {frozenset([1, n-2]), frozenset([2, n-3])})
                self.assertTrue(all(len(t) == 1 for t in tops[1:n]))

    def test_every_rule_through_six(self):
        for n in range(1, 7):
            board, seen = Boards(n), 0
            for seen, table in enumerate(rules(n), 1):
                self.assertLessEqual(board.width(table.__contains__), widest(n))
            self.assertEqual(seen, (1, 1, 2, 8, 72, 1706)[n-1])
            self.assertEqual(board.width(permits([{1, 3}, {3, 5}])), widest(n))

    def test_every_rule_on_seven(self):
        """All 142,333 rules with at most three centers, grouped by what the last row sees."""
        board, short = Boards(7), Boards(6)
        seen, ties = Counter(), 0
        for table in rules(6):
            _, a, _ = values(6, table)
            score = {t: sum(a[i] for i in t) for t in table if len(t) < 3 and 6 not in t}
            # Two or more maximizers at row 7. Compare routes in the full seven-row graph.
            by = {}
            for t, v in score.items():
                by.setdefault(v, []).append(t)
            widths = {}
            for tied in by.values():
                for k in range(2, len(tied)+1):
                    for tops in combinations(tied, k):
                        full = table | {t | {7} for t in below(tops)}
                        widths[frozenset(tops)] = board.width(full.__contains__)
                        ties += 1
            # One maximizer. The two sides are independent copies of a six-row transfer.
            for t in score:
                wide = short.width(table.__contains__, goal=parked(6, t, True))
                self.assertLessEqual(wide, 2)
            # Now every permission table for the last row.
            pairs = sorted((t for t in score if len(t) == 2), key=sorted)
            for k in range(6):
                for singles in combinations(range(1, 6), k):
                    usable = [t for t in pairs if t <= set(singles)]
                    for flags in product((0, 1), repeat=len(usable)):
                        last = ({frozenset()} | {frozenset([i]) for i in singles}
                                | {t for t, yes in zip(usable, flags) if yes})
                        peak = max(score[t] for t in last)
                        tops = frozenset(t for t in last if score[t] == peak)
                        full = table | {t | {7} for t in last}
                        wide = widths.get(tops, 2)
                        self.assertEqual(wide == 16, attains(7, full.__contains__))
                        seen[wide] += 1
        # The entry 2 also counts the rules of width zero.
        self.assertEqual((sum(seen.values()), ties), (142333, 210))
        self.assertEqual(seen, {2: 141487, 14: 558, 16: 288})

    def test_common_start(self):
        """The tie lemma from every parked start, by geodesic intervals on six rows."""
        board, checked, worst = Boards(6), 0, 0
        for table in rules(6):
            _, a, _ = values(6, table)
            score = {t: sum(a[i] for i in t) for t in table if 6 not in t}
            ties = [(s, t) for s, t in combinations(sorted(score, key=sorted), 2)
                    if score[s] == score[t]]
            for s, t in ties:
                ends = [board.distances(table.__contains__, parked(6, x, True)) for x in (s, t)]
                for q in table:
                    home = board.distances(table.__contains__, parked(6, q))
                    far = [home[parked(6, x, True)] for x in (s, t)]
                    self.assertEqual(far[0], far[1])
                    shared = max(home[v] for v in home if all(
                        home[v]+e[v] == far[0] for e in ends))
                    worst = max(worst, far[0]-shared)
                    checked += 1
        self.assertEqual((checked, worst), (3177, 2**3-1))

    def test_sampled_rules(self):
        """Random rules with any number of centers and a tie at the last row."""
        random = Random(31)
        for n, count in ((8, 40), (9, 12)):
            board, options, found = Boards(n), centered(n), 0
            while found < count:
                density = random.choice((0.3, 0.5, 0.7, 0.9))
                table = {frozenset()} | {frozenset([i]) for i in range(1, n+1)}
                for s in options:
                    if random.random() < density and all(s-{j} in table for j in s):
                        table.add(s)
                if len(values(n, table)[2][n]) < 2:
                    continue
                found += 1
                wide = board.width(table.__contains__)
                if attains(n, table.__contains__):
                    self.assertEqual(wide, widest(n))
                else:
                    self.assertLessEqual(wide, widest(n)-2)

    def test_scope(self):
        """The remarks at the end of the note and the numbers for the open question."""
        def words(n, table):
            board = Boards(n)
            rows = board.layers(permits(table), "L"*n, "L"*(n-1)+"R")
            return [tuple(next((i+1)*(1 if (x, y) in (("L", "C"), ("C", "R")) else -1)
                               for i, (x, y) in enumerate(zip(u, v)) if x != y)
                          for u, v in zip(p, p[1:])) for p in board.routes(rows)]

        def mixed(table, n):
            """Windows between scripts with equal inventories after one more lonely row."""
            found = words(n, table)
            self.assertEqual(len(found), 4)
            gaps = []
            for v, w in combinations(found, 2):
                if Counter(v) == Counter(w):
                    i, j = difference(v, w)
                    gaps.append(j-i)
            return gaps, len(found[0])

        for n in (8, 9, 10):
            self.assertEqual(mixed(groups(n-1), n), ([11*2**(n-4)-32], 10*2**(n-3)-66))
        self.assertEqual(mixed([{2, 6}, {5, 7}, {2, 6, 10}, {1, 7, 10}], 11), ([1400], 2670))
        # A shorter solution with a larger share in one edit.
        board = Boards(8)
        allowed = permits([{2, 4}, {3, 5, 7}, {3, 5, 8}, {1, 4, 6}, {1, 6, 8}])
        self.assertEqual(len(board.layers(allowed, "L"*8, "L"*7+"R"))-1, 114)
        self.assertEqual(board.width(allowed), 28)

    def test_note(self):
        note = Path(__file__).resolve().parents[1] / "research" / "travel" / "night_gap.md"
        strips = note.read_text(encoding="utf-8").split("~~~")[3].strip().split("\n\n")
        a, b = scripts(7)
        i, j = difference(a, b)
        self.assertEqual({tuple(map(int, s.split())) for s in strips}, {a[i:j], b[i:j]})
        self.assertEqual((list(replay(7, a))[i], list(replay(7, a))[j]), ("LRCRRRL", "LRCRRRR"))


if __name__ == "__main__":
    unittest.main()
