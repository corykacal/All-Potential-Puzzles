"""Checks for research/universal/planar_part_review.md. Run with python -B lab/test_planar_part_review.py"""
import os
import random
import sys
import unittest
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import planar_part_review as review


class Board(unittest.TestCase):
    def setUp(self):
        self.out, self.near, self.squares, self.home = review.report()

    def test_projective_plane(self):
        out = self.out
        self.assertEqual((out["poses"], out["missed"], out["steps"], out["squares"]), (113, 0, 224, 112))
        self.assertTrue(out["surface"])
        self.assertEqual((out["H1"], out["H2"]), ((0, [2]), 0))
        self.assertEqual((out["betti mod 2"], out["betti mod 3"]), ((1, 1, 1), (1, 0, 0)))

    def test_double_cover_is_a_sphere(self):
        self.assertEqual(self.out["cover"], (226, 1, True))
        self.assertEqual((self.out["cover Euler"], self.out["cover H1"]), (2, (0, [])))

    def test_one_lap_stays_and_two_laps_shrink(self):
        self.assertEqual(self.out["laps"], {"A": 1, "B": 1, "C": 1})
        for room in ((1, 1), (3, 1), (1, 3)):
            walk = review.lap(room, self.home)
            used, last = review.replay(walk, review.shrink_twice(self.near, self.squares, walk), self.squares)
            self.assertEqual((len(used), len(set(used)), len(last)), (112, 112, 2))

    def test_a_corner_can_be_cut(self):
        """One position less, and the same shape, but no longer a closed surface: one home square sticks out."""
        out = review.report(page_texts=review.CORNER_CUT)[0]
        self.assertEqual((out["poses"], out["steps"], out["squares"]), (112, 222, 111))
        self.assertEqual((out["surface"], out["H1"], out["H2"]), (False, (0, [2]), 0))


class Proof(unittest.TestCase):
    def test_fiber_cases(self):
        sizes = {"Y": 7, "two bars": 12, "three bars": 20, "stool": 13}
        for name, parts in review.controllers().items():
            self.assertEqual(len(parts[0]), sizes[name])
            self.assertEqual(review.fiber_cases(*parts), 35)

    def test_plans_from_the_text(self):
        rng = random.Random(4)
        cases = [(0, []), (0, [[]]), (0, [[], []]), (1, []), (1, [[]]), (1, [[1, 1]]), (1, [[-1, -1]]),
                 (1, [[1, 1, -1]]), (1, [[1, -1]]), (2, [[1, 2, -1, -2]]), (2, [[1, 2, 1, -2]]),
                 (2, [[2, 1, 1, -2, -1, -1, -1]]), (3, [[1, 2, 3], [-3, 2]])]
        for _ in range(6):
            s = rng.randint(1, 3)
            cases.append((s, [[rng.choice((1, -1)) * rng.randint(1, s) for _ in range(rng.randint(0, 4))]
                              for _ in range(rng.randint(1, 2))]))
        for s, words in cases:
            with self.subTest(s=s, words=words):
                plan = review.text_plan(s, words)
                review.check_plan(*plan)
                near, squares = review.plan_space(*plan)
                self.assertEqual(review.components(near), 1)
                for p in (2, 3, 5):
                    self.assertEqual(review.betti(near, squares, p), review.betti_of_presentation(s, words, p))
                if s == 1 and len(near) < 800:
                    self.assertEqual(review.maps_of_space(near, squares), review.maps_of_presentation(s, words))

    def test_groups_with_two_generators(self):
        for words in ([[1, 2]], [[1, 2, -1, -2]]):
            near, squares = review.plan_space(*review.text_plan(2, words))
            self.assertEqual(review.maps_of_space(near, squares), review.maps_of_presentation(2, words))


class Solids(unittest.TestCase):
    def test_plate_and_stool(self):
        """With a lever of a million steps the true solids overlap exactly in the boxes of the ideal model,
        apart from poses closer than 1/10000 of a step to a face of a box."""
        home, pages = review.read(review.HOME), [review.read(p) for p in review.PAGES]
        bounds, rng, lever = review.foot_bounds(home, pages), random.Random(9), 10 ** 6
        places, seen = review.stool_places(bounds, lever), [0, 0]
        small = Fraction(1, 10 ** 4)
        for n in range(1500):
            arm, e, t = rng.choice(review.STOOL), rng.randrange(4), Fraction(rng.randint(0, 16), 16)
            heights = tuple(p + (q - p) * t for p, q in zip(arm[e], arm[e + 1]))
            if n % 2:
                x = tuple(Fraction(rng.randint(0, 64), 16) for _ in range(2))
            else:
                free = [p for p, limits in sorted(bounds.items())
                        if all(low <= h <= high for h, (low, high) in zip(arm[e], limits))]
                x = tuple(min(Fraction(4), max(Fraction(0), v + Fraction(rng.randint(-4, 4), 16)))
                          for v in rng.choice(free))
            inner = review.in_boxes(bounds, x, heights, review.ALPHA - small)
            if inner == review.in_boxes(bounds, x, heights, review.ALPHA + small):
                self.assertEqual(review.solids_meet(places, x, heights, lever), inner)
                seen[inner] += 1
        self.assertGreater(min(seen), 300)


if __name__ == "__main__":
    unittest.main()
