"""Seven-switch gate census. See research/spaces/face_twin_census.md.

Python 3.10+. Use --full to classify all 2^20 boards and lift every shortest
solution of the seven boards in one extremal timing class. No saved output.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations
from operator import itemgetter
import sys
import unittest


V = (1, 2, 3, 4, 5, 6)
PAIRS = list(combinations(V, 2))
HALF = [(1, *e) for e in combinations(V[1:], 2)]
TRIPLES = HALF + [tuple(i for i in V if i not in f) for f in HALF]
INDEX = {f: 1 << i for i, f in enumerate(TRIPLES)}
# Each pair occurs in at most four triples. The base-5 sum has no carries.
SCORES = [sum(5 ** PAIRS.index(e) for e in combinations(f, 2)) for f in TRIPLES]
BOUNDARY = [sum(1 << PAIRS.index(e) for e in combinations(f, 2)) for f in TRIPLES]


def indices(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def masks(labels):
    return sum(INDEX[tuple(map(int, t))] for t in labels.split())


HIGH = masks("124 125 126 134 135 136 234 235 236 456")
LOW = masks("123 124 125 134 136 156 235 236 246 345")
TRADE = (masks("125 123 345 134 235 145 136 246"),
         masks("125 123 345 134 135 245 236 146"))


def twins():
    yield HIGH
    for f in permutations((4, 5, 6)):
        board = HIGH ^ INDEX[4, 5, 6] ^ INDEX[1, 2, 3]
        for x, y in enumerate(f, 1):
            removed = tuple(i for i in (1, 2, 3) if i != x) + (y,)
            added = (x,) + tuple(i for i in (4, 5, 6) if i != y)
            board ^= INDEX[removed] | INDEX[added]
        yield board


def beta(board):
    """Top nullity over F2, using edge rows and triangle columns."""
    pivots = {}
    for i in indices(board):
        x = BOUNDARY[i]
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return board.bit_count() - len(pivots)


def subsets(mask):
    current = mask
    yield current
    while current:
        current = (current - 1) & mask
        yield current


def families():
    """Stream equivalence classes. Pair counts determine the occupancy of
    each complementary pair of triples, so different batches cannot collide.
    """
    for single in range(1024):
        groups = defaultdict(list)
        for head in subsets(single):
            board = head | ((single ^ head) << 10)
            groups[sum(SCORES[i] for i in indices(board))].append(board)
        for both in subsets(1023 ^ single):
            common = both | (both << 10)
            for group in groups.values():
                yield [common | board for board in group]


def relabelings(pair):
    """All common permutations of a pair ordered by decreasing beta."""
    result = set()
    left, right = (list(indices(b)) for b in pair)
    for p in permutations(V):
        image = [INDEX[tuple(sorted(p[i-1] for i in f))] for f in TRIPLES]
        result.add((sum(image[i] for i in left), sum(image[i] for i in right)))
    return result


def census():
    sizes, differences, trades, orbits = Counter(), Counter(), Counter(), Counter()
    changed, seen = set(), set()
    for group in families():
        sizes[len(group)] += 1
        if len(group) == 1:
            continue
        if HIGH in group and set(group) != set(twins()):
            raise AssertionError("Unexpected board in the extremal timing class")
        ranked = sorted(((beta(b), b) for b in group), reverse=True)
        for (r, x), (s, y) in combinations(ranked, 2):
            trades[(x ^ y).bit_count() // 2] += 1
            if r != s:
                if (x ^ y).bit_count() != 8:
                    raise AssertionError(("unexpected trade size", x, y))
                changed.add((x, y))
                differences[x.bit_count(), r - s] += 1
                if (x, y) not in seen:
                    orbit = relabelings((x, y))
                    orbits[x.bit_count(), r - s, len(orbit)] += 1
                    seen.update(orbit)
    if changed != seen or TRADE not in changed or (HIGH, LOW) not in changed:
        raise AssertionError("Relabeling check or expected example failed")
    return sizes, trades, differences, orbits


def plays(board):
    """Replay the 7! permutations, with 7 denoting release of the gate."""
    for word in permutations((*V, 7)):
        active = {7}
        route = [[7]]
        for v in word:
            active ^= {v}
            if not active or (7 in active and len(active) > 4):
                break
            if 7 in active and len(active) == 4 and not board & INDEX[tuple(sorted(active - {7}))]:
                break
            route.append(sorted(active))
        else:
            yield word, route


def product_spec(board):
    """The extremal boards need no explicit four-number exclusion."""
    return dict(vertices=7, forbidden=[[*t, 7] for t in TRIPLES if not board & INDEX[t]])


class TwinTests(unittest.TestCase):
    def test_extremal_timings(self):
        reference = None
        for i, board in enumerate(twins()):
            self.assertEqual((board.bit_count(), beta(board)), (10, 0 if i else 2))
            slots = [tuple(word.index(v) for v in (*V, 7)) for word, _ in plays(board)]
            self.assertEqual(len(slots), 1800)
            observations = [Counter(map(itemgetter(6, x-1, y-1), slots)) for x, y in PAIRS]
            if reference is None:
                reference = observations
            self.assertEqual(reference, observations)
        self.assertEqual((beta(TRADE[0]), beta(TRADE[1])), (1, 0))

    def test_four_probes(self):
        boards = list(twins())
        self.assertEqual(len(set(boards)), 7)
        self.assertEqual(boards[1], LOW)
        for bit in INDEX.values():
            self.assertIn(sum(bool(b & bit) for b in boards), (1, 2, 5, 6))
        probes = masks("156 146 256 246")
        self.assertEqual(len({b & probes for b in boards}), 7)

    def test_gate_compiler(self):
        if __package__:
            from . import face_lift
        else:
            import face_lift
        for board in twins():
            spec = product_spec(board)
            # Test all 128 assignments, including the empty forbidden state.
            legal = []
            for state in range(128):
                active = {i+1 for i in indices(state)}
                available = bool(active) and not any(active.issuperset(f) for f in spec["forbidden"])
                numbers = tuple(sorted(active - {7}))
                wanted = bool(active) and (7 not in active or len(numbers) < 3 or
                                           len(numbers) == 3 and bool(board & INDEX[numbers]))
                self.assertEqual(available, wanted)
                if available:
                    legal.append(active)
            self.assertEqual(len(legal), 95)
            count = 0
            for _, route in plays(board):
                bank = face_lift.compile_bank({**spec, "route": route})
                self.assertEqual((bank["bars"], len(bank["plates"])), (21, 25))
                visible = [{7}]
                for move in face_lift.triangle.lift(bank)["moves"]:
                    if move.get("bar", 8) <= 7:
                        v = move["bar"]
                        self.assertEqual(move["height"], 0 if v in visible[-1] else 24)
                        visible.append(visible[-1] ^ {v})
                self.assertEqual(visible, list(map(set, route)))
                count += 1
                if not FULL:
                    break
            self.assertEqual(count, 1800 if FULL else 1)

    def test_census(self):
        self.assertEqual(list(subsets(5)), [5, 4, 1, 0])
        if not FULL:
            # The small default still checks both explicit relabeling classes.
            self.assertEqual(len(relabelings(TRADE)), 360)
            self.assertEqual(len(relabelings((HIGH, LOW))), 120)
            return
        sizes, trades, differences, orbits = census()
        self.assertEqual(sizes, {1: 950564, 2: 37650, 3: 5340, 4: 1080,
                                 5: 360, 6: 70, 7: 20, 12: 1})
        self.assertEqual(sum(n * c for n, c in sizes.items()), 1 << 20)
        self.assertEqual(trades, {4: 61440, 6: 3840, 10: 6})
        self.assertEqual(differences, {(8, 1): 360, (9, 1): 2160, (10, 1): 4680,
                                       (10, 2): 120, (11, 1): 2160, (12, 1): 360})
        self.assertEqual(orbits, {(8, 1, 360): 1, (9, 1, 720): 3, (10, 1, 720): 6,
                                  (10, 1, 360): 1, (10, 2, 120): 1, (11, 1, 720): 3,
                                  (12, 1, 360): 1})


FULL = False
if __name__ == "__main__":
    if "--full" in sys.argv:
        sys.argv.remove("--full")
        FULL = True
    unittest.main()
