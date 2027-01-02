"""Check research/travel/claw_ring.md: reversals needed by one ring with K two-tooth claws."""

from collections import defaultdict, deque
from itertools import combinations_with_replacement, permutations
from random import Random
import unittest

# Stops 0..n-1 lie on a circle. Mark i lies between stops i and i+1. A claw is (opening mark, closing mark).


def steps(n, claws):
    opens, closes = [0] * n, [0] * n
    for j, (a, b) in enumerate(claws):
        opens[a] |= 1 << j
        closes[b] |= 1 << j

    def step(p, state, d):
        mark = p if d == 1 else (p - 1) % n
        return (p + d) % n, state & ~closes[mark] | opens[mark]
    return step


def searched(n, claws):
    """Most reversals over all starts with any claws open, or None if a start cannot win."""
    step, full = steps(n, claws), (1 << len(claws)) - 1
    nodes = [(p, s, d) for p in range(n) for s in range(full + 1) for d in (1, -1)]
    back = defaultdict(list)
    for p, s, d in nodes:
        back[(*step(p, s, d), d)].append((p, s, d))
    cost = {(p, full, d): 0 for p in range(n) for d in (1, -1)}
    queue = deque(cost)
    while queue:
        node = queue.popleft()
        p, s, d = node
        for other, more in [(x, 0) for x in back[node]] + [((p, s, -d), 1)]:
            if cost[node] + more < cost.get(other, len(nodes)):
                cost[other] = cost[node] + more
                (queue.append if more else queue.appendleft)(other)
    if len(cost) < len(nodes):
        return None
    return max(min(cost[p, s, 1], cost[p, s, -1]) for p, s, _ in nodes)


def quick(n, claws):
    """The same number from Theorem 1, without a search."""
    best = None
    for p in range(n):
        right, left = [], []
        for a, b in claws:
            ra, rb = (a - p) % n + 1, (b - p) % n + 1
            if ra < rb:
                right.append((ra, n + 1 - rb, 1))
            else:
                left.append((rb, n + 1 - ra, -1))
        if any(j[0] >= k[0] and j[1] <= k[1] for j in right for k in left):
            continue
        for first in (1, -1):
            swing = []
            for claw in sorted(right + left, key=lambda c: -c[0] - c[1]):
                rho, lam, hand = claw
                before = [number for other, number in swing if other[2] != hand
                          and (lam <= other[1] if hand == 1 else rho <= other[0])]
                number = max(before, default=0) + 1
                if (number % 2 == 1) != (hand == first):
                    number += 1
                swing.append((claw, number))
            turns = max(number for _, number in swing) - 1
            best = turns if best is None else min(best, turns)
    return best


def nested(k):
    """Marks in the order l_K..l_1 r_1..r_K. Odd claws open on the left and even claws on the right."""
    return 2 * k, [(k - j, k - 1 + j) if j % 2 else (k - 1 + j, k - j) for j in range(1, k + 1)]


class ClawRing(unittest.TestCase):
    def agree(self, n, claws):
        found = searched(n, claws)
        self.assertEqual(found, quick(n, claws), (n, claws))
        if found is not None:
            self.assertLessEqual(found, max(0, len(claws) - 2), (n, claws))
        return found

    def test_every_small_ring(self):
        for n in range(2, 7):
            pairs = list(permutations(range(n), 2))
            for k in (1, 2, 3):
                for claws in combinations_with_replacement(pairs, k):
                    self.agree(n, claws)

    def test_random_rings(self):
        random, seen = Random(2), set()
        for _ in range(3000):
            k = random.choice((4, 5, 6))
            n = random.randint(4, 2 * k)
            seen.add((k, self.agree(n, [random.sample(range(n), 2) for _ in range(k)])))
        self.assertTrue({(4, 2), (5, 3), (6, 2), (6, None)} <= seen, seen)

    def test_nested_rings_reach_the_bound(self):
        for k in range(2, 10):
            self.assertEqual(self.agree(*nested(k)), k - 2)
        for k in range(10, 60):
            self.assertEqual(quick(*nested(k)), k - 2)

    def test_written_solution(self):
        for k in range(3, 12):
            n, claws = nested(k)
            step = steps(n, claws)
            p, state, d, turns = (claws[-1][0] + (1 if k % 2 == 0 else 0)) % n, 0, -1 if k % 2 == 0 else 1, 0
            for j in range(k - 1, 1, -1):       # just past the opening mark of claw j, then turn back
                target = (claws[j - 1][0] + (1 if d == 1 else 0)) % n
                while p != target:
                    p, state = step(p, state, d)
                d, turns = -d, turns + 1
            while p != k - 1:                   # the stop between l_2 and l_1
                p, state = step(p, state, d)
            self.assertEqual((state, turns), ((1 << k) - 1, k - 2))

    def test_talon(self):
        marks = [(8, 2), (0, 9), (4, 3), (9, 10), (3, 8)]
        self.assertEqual(self.agree(12, marks), 3)


if __name__ == "__main__":
    unittest.main()
