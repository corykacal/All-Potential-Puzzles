"""Small checks of the two-register construction with lagging gates."""
import random
import unittest

if __package__:
    from .loops_compact import (Circuit, build_cells, check_lemma, check_puzzle,
                                e_differ, e_one_bit, e_triangle, random_circuit)
else:
    from loops_compact import (Circuit, build_cells, check_lemma, check_puzzle,
                               e_differ, e_one_bit, e_triangle, random_circuit)


class LoopsCompact(unittest.TestCase):
    def test_lemma_random_circuits(self):
        rng = random.Random(1)
        for n, g in [(1, 2), (1, 3), (2, 3), (2, 4), (2, 5)]:
            for _ in range(3):
                self.assertTrue(check_lemma(random_circuit(n, g, rng))["ok"])

    def test_puzzles(self):
        for n, e, b1 in [(1, e_differ, 0), (2, e_one_bit, 1), (2, e_differ, 3), (2, e_triangle, 1)]:
            r = check_puzzle(n, e)
            self.assertTrue(r["ok"])
            self.assertEqual(r["betti_G"][1:] or [0], [b1])

    def test_controls_fail(self):
        self.assertFalse(check_puzzle(2, e_one_bit, order=False)["ok"])
        self.assertFalse(check_puzzle(2, e_one_bit, copy=False)["ok"])
        self.assertFalse(check_puzzle(2, e_one_bit, variant="b_always")["ok"])

    def test_flag_segment_is_alone(self):
        # While the flag moves, every other piece rests: the cells where the
        # flag moves are single segments, one for each pair with C(p,q) = 1.
        c = Circuit(1, [("XNOR", ("a", 0), ("b", 0))])
        cells = build_cells(c)
        moving = [x for x in cells if x[0] == 1]
        self.assertEqual(len(moving), 2)
        self.assertTrue(all(sum(v & 1 for v in x) == 1 for x in moving))


if __name__ == "__main__":
    unittest.main()
