"""Regression witnesses for the classification through dimension three."""
from itertools import combinations, product
import unittest

if __package__:
    from .exit_links import classify
else:
    from exit_links import classify


def cone(facets):
    return [(*face, -1) for face in facets]


def torus():
    def vertex(i, j):
        return 3*(i % 3) + j % 3
    for i, j in product(range(3), repeat=2):
        for b in (vertex(i+1, j), vertex(i, j+1)):
            yield vertex(i, j), b, vertex(i+1, j+1)


class Exits(unittest.TestCase):
    def test_forks(self):
        for k in range(1, 4):
            self.assertEqual(classify([(*range(k), x) for x in (4, 5, 6)]),
                             "branching ridge")
        self.assertEqual(classify([(1, 2), (1, 3, 4)]), "mixed dimensions")
        self.assertEqual(classify([(1, 2, 3), (1, 4, 5)]), "disconnected link")
        self.assertEqual(classify([(0,), (0, 1), (1, 2)]), "yes")

    def test_low_dimension(self):
        for k in range(1, 5):
            self.assertEqual(classify([range(k)], True), "yes")
            if k > 1:
                self.assertEqual(classify(combinations(range(k+1), k), True), "yes")
        with self.assertRaises(ValueError):
            classify([(1,), (2,)])
        with self.assertRaises(ValueError):
            classify([range(5)])

    def test_tip(self):
        plane = [tuple(map(int, s)) for s in
                 "123 124 135 146 156 236 245 256 345 346".split()]
        self.assertEqual(classify(plane, True), "yes")
        self.assertEqual(classify(cone(plane)), "yes")
        self.assertEqual(classify(cone(plane), True), "projective link")
        self.assertEqual(classify(list(torus()), True), "yes")
        self.assertEqual(classify(cone(torus())), "infinite link group")
        self.assertEqual(classify(cone(plane[1:])), "infinite link group")


if __name__ == "__main__":
    unittest.main()
