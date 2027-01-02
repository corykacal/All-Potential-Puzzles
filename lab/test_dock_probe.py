"""Shuttle puzzle from research/boards/dock_probe.md. Run py -3 -B lab/test_dock_probe.py."""

from functools import cache
from itertools import permutations
from math import factorial
import unittest

if __package__:
    from .dock_rank import links
else:
    from dock_rank import links


def limit(n):
    return n * (n - 1) // 2 + n // 2 - 1 if n > 1 else 0


def discover(n, probe):
    """Return the permutation. A probe takes directed dock IDs, home 0..n-1,
    far n..2n-1, and returns True for a block. No other secret access.
    """
    answer = [None] * n
    pin = None

    def sweep(home, far, misses):
        nonlocal pin
        if not home:
            return
        a = home[0]
        fresh = [r for r in far if r not in misses]
        k = len(fresh) - 1
        if k == 0:
            answer[a] = fresh[0] - n
            sweep(home[1:], [r for r in far if r != fresh[0]], set())
            return

        b = home[1]
        skipped = {a: set(misses), b: set()}
        if len(home) == 2:
            walk = [a, fresh[0]]
        else:
            walk = [a] if k % 2 else []
            for i, r in enumerate(fresh[:-1]):
                walk.extend([r, b if (k - i) % 2 else a])

        if pin is not None and pin != walk[0]:
            # Positioning stroke. Its answer may be ignored, even on a block.
            probe(pin, walk[0])
        for u, v in zip(walk, walk[1:]):
            x, r = sorted((u, v))
            if probe(u, v):
                pin = None
                break
            pin = v
            skipped[x].add(r)
        else:
            x, r = a, fresh[-1]
        answer[x] = r - n
        other = b if x == a else a
        sweep([c for c in home if c != x], [s for s in far if s != r],
              skipped[other] - {r})

    sweep(list(range(n)), list(range(n, 2 * n)), set())
    return tuple(answer)


def preset(n):
    """An Euler walk of the queried cells. The omitted cells form a tree."""
    if n < 2:
        return []
    edges = {(i, n + j) for i in range(n) for j in range(n)
             if (i > 0 and j > 0 if n % 2 else i - j not in (0, 1))}
    stack = [1 if n % 2 else 0]
    reverse = []
    while stack:
        u = stack[-1]
        edge = next((e for e in edges if u in e), None)
        if edge is None:
            reverse.append(stack.pop())
        else:
            edges.remove(edge)
            stack.append(sum(edge) - u)
    return reverse[::-1]


def independent(n, depth):
    """Bounded exact game search with no sweep or parity assumptions."""
    guesses = tuple(permutations(range(n)))
    masks = [[sum(1 << b for b, p in enumerate(guesses) if p[i] == j)
              for j in range(n)] for i in range(n)]

    @cache
    def win(belief, pin, left):
        if belief.bit_count() <= 1:
            return True
        if belief.bit_count() > 1 << left:
            return False
        if pin is None:
            return any(win(belief, u, left) for u in range(2 * n))
        start = n if pin < n else 0
        for v in range(start, start + n):
            i, r = sorted((pin, v))
            block = belief & masks[i][r - n]
            if (win(belief ^ block, v, left - 1)
                    and win(block, None, left - 1)):
                return True
        return False

    result = win((1 << len(guesses)) - 1, None, depth)
    win.cache_clear()
    return result


class Shuttle(unittest.TestCase):
    def test_contact(self):
        for family, labels in (("2", (1, 3, 5)), ("pinched", (2, 5, 7))):
            _, (clear, block) = links(family)
            probe = sum(1 << (i - 1) for i in labels)
            self.assertIn(probe, clear)
            self.assertNotIn(probe, block)
            for i in labels:
                self.assertIn(probe ^ (1 << (i - 1)), clear & block)

    def test_feedback(self):
        for n in range(2, 9):
            worst = 0
            for p in permutations(range(n)):
                pin, cost = None, 0

                def contact(u, v):
                    nonlocal pin, cost
                    if pin is not None and pin != u:
                        raise AssertionError("Shuttle moved without release")
                    i, r = sorted((u, v))
                    if not 0 <= i < n <= r < 2 * n:
                        raise AssertionError("Invalid crossing")
                    block = p[i] == r - n
                    pin = None if block else v
                    cost += 1
                    return block

                self.assertEqual(discover(n, contact), p)
                worst = max(worst, cost)
            self.assertEqual(worst, limit(n))

    def test_preset(self):
        for n in range(2, 8):
            walk = preset(n)
            edges = [sorted(e) for e in zip(walk, walk[1:])]
            self.assertEqual(len(edges), (n - 1) ** 2)
            self.assertTrue(all(0 <= i < n <= r < 2 * n for i, r in edges))
            records = {tuple(p[i] == r - n for i, r in edges)
                       for p in permutations(range(n))}
            self.assertEqual(len(records), factorial(n))

    def test_minimax(self):
        for n in range(2, 5):
            self.assertFalse(independent(n, limit(n) - 1))
            self.assertTrue(independent(n, limit(n)))


if __name__ == "__main__":
    unittest.main()
