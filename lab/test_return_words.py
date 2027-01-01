"""Replay complete traversals using actual sampled motion, independently of table prices."""
from itertools import product
import unittest

if __package__:
    from .return_words import components, distances, lost_frontier, price
else:
    from return_words import components, distances, lost_frontier, price


def observed(word, settings, rates, rail):
    z = (0,)*len(settings[0])
    poses = [(0, *z)]
    for step, label in enumerate(word):
        u = settings[label-1]
        poses.extend([(1+step%2, *u), (2-step%2, *u)])
    poses.append((3, *z))
    return tuple(sum(sum(abs(x-y)*p for x, y, p in zip(a, b, (r, *c)))
                     for a, b in zip(poses, poses[1:])) for r, c in zip(rail, rates))


def reduce_word(word):
    stack = []
    for i in word:
        if stack and i == stack[-1]:
            stack.pop()
        else:
            stack.append(i)
    return tuple(stack)


class WordTests(unittest.TestCase):
    def test_raw_walks(self):
        poses, rates, rail = [(1, 0), (1, 1), (0, 2)], [[2, 1], [1, 2]], [2, 3]
        table = distances(poses, rates)
        for caps in [(10, 13), (16, 21), (20, 27), (23, 25)]:
            want = set()
            for n in range(1, min(b//p-2 for b, p in zip(caps, rail))+1, 2):
                for w in product([1, 2, 3], repeat=n):
                    cost = observed(w, poses, rates, rail)
                    if all(a <= b for a, b in zip(cost, caps)):
                        want.add(reduce_word(w))
            self.assertEqual(want, set(components(rail, table, caps)))

    def test_words_recover_distances(self):
        poses, rates, rail = [(2, 1), (2, 3), (1, 4)], [[1, 2], [3, 1]], [1, 2]
        table = distances(poses, rates)
        for i, j in product(range(1, 4), repeat=2):
            if i == j:
                continue
            one = observed((i,), poses, rates, rail)
            three = observed((i, j, i), poses, rates, rail)
            self.assertEqual(three, price((i, j, i), rail, table))
            self.assertEqual(tuple(a-b-2*p for a, b, p in zip(three, one, rail)),
                             tuple(2*d for d in table[i][j]))

    def test_first_loss(self):
        a = distances([(1,), (2,)], [[1]])
        b = distances([(1, 0), (0, 1)], [[1, 2]])
        self.assertEqual(lost_frontier([1], a), {(9,): (1, 2, 1)})
        self.assertFalse(lost_frontier([1], b))
        for cap in range(5, 20):
            first = set(components([1], a, [cap]))
            second = set(components([1], b, [cap]))
            self.assertLessEqual(second, first)
            if cap <= 9:
                self.assertEqual(first-second, {(1, 2, 1)} if cap == 9 else set())
        a = distances([(1,), (2,), (3,)], [[1]])
        self.assertEqual(len(list(components([1], a, [11]))), 11)


if __name__ == '__main__':
    unittest.main()
