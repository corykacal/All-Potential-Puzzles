"""Independent endpoint DP and exact rank checks for finite box calibration."""
from itertools import product
from fractions import Fraction as Q
from random import Random
import unittest

if __package__:
    from .box_readings import count, horizon, learn, predict, travel, twins
else:
    from box_readings import count, horizon, learn, predict, travel, twins


def words(k, n):
    if not n:
        yield ()
        return
    for w in words(k, n-1):
        for a in range(k):
            if not w or a != w[-1]:
                yield w+(a,)


def endpoint_dp(w, boxes, rail, prices):
    total = rail*(len(w)+2)
    for j, price in enumerate(prices):
        grid = {x for box in boxes for x in box[j]}
        layer = {0: 0}
        for a in w:
            lo, hi = boxes[a][j]
            layer = {x: min(cost+abs(x-y) for y, cost in layer.items())
                     for x in grid if lo <= x <= hi}
        total += price*min(cost+x for x, cost in layer.items())
    return total


def rank(matrix):
    basis = {}
    for row in matrix:
        v = list(map(Q, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = [x/v[i] for x in v]
                break
            v = [x-v[i]*y for x, y in zip(v, basis[i])]
    return len(basis)


class Calibration(unittest.TestCase):
    def test_lower_examples(self):
        for k, cubes in product(range(2, 6), (False, True)):
            left, right, witness = twins(k, cubes)
            self.assertEqual(len(witness), horizon(k))
            for n in range(1, len(witness), 2):
                for w in words(k, n):
                    self.assertEqual(travel(w, left), travel(w, right))
            self.assertNotEqual(travel(witness, left), travel(witness, right))
            for boxes in (left, right):
                self.assertTrue(all(lo < hi for box in boxes for lo, hi in box))
                if cubes:
                    self.assertTrue(all(hi-lo == 1 for box in boxes for lo, hi in box))
                self.assertEqual(travel(witness, boxes),
                                 endpoint_dp(witness, boxes, 1, [1]*len(boxes[0])))

    def test_against_endpoint_search(self):
        rng = Random(152)
        for k in (1, 2, 3, 4, 5, 6):
            boxes = [[(2*i+1, 2*i+2)] + [tuple(sorted(rng.sample(range(8), 2)))
                     for _ in range(3)] for i in range(k)]
            rail = Q(7, 3)
            rates = [2, 3, 1, 4]
            queries = set()

            def measure(w):
                self.assertNotIn(w, queries)
                self.assertEqual(len(w) % 2, 1)
                self.assertTrue(all(i != j for i, j in zip(w, w[1:])))
                queries.add(w)
                return endpoint_dp(w, boxes, rail, rates)

            table = learn(k, rail, measure)
            self.assertEqual(len(queries), count(k))
            self.assertEqual(max(map(len, queries)), horizon(k))
            if k < 2:
                continue
            for _ in range(32):
                w = [0]
                for j in range(24):
                    w.append((w[-1]+rng.randrange(1, k)) % k)
                exact = endpoint_dp(w, boxes, rail, rates)
                self.assertEqual(travel(w, boxes, rail, rates), exact)
                self.assertEqual(predict(w, rail, *table), exact)

    def test_unknown_rail(self):
        for boxes in twins(3, cubes=True)[:2]:
            rail = Q(7, 3)
            weights = list(range(1, len(boxes[0])+1))
            table = learn(3, 0, lambda w: travel(w, boxes, rail, weights))
            for n in range(1, 10, 2):
                for w in words(3, n):
                    self.assertEqual(predict(w, 0, *table),
                                     endpoint_dp(w, boxes, rail, weights))
        with self.assertRaises(ValueError):
            learn(3, -1, lambda w: 0)

    def test_rank(self):
        for k in range(1, 5):
            checks = []
            learn(k, 1, lambda w: checks.append(w) or 0)
            matrix = []
            for codes in product([(0, 1), (1, 2), (2, 3)], repeat=k):
                boxes = [[pair] for pair in codes]
                matrix.append([endpoint_dp(w, boxes, 0, [1]) for w in checks])
            self.assertEqual(rank(matrix), count(k))


if __name__ == '__main__':
    unittest.main()
