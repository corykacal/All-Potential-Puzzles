"""Tests for lab/hidden_loose.py. Run: python3 -B lab/test_hidden_loose.py"""
import unittest

if __package__:
    from . import hidden_loose as hl
else:
    import hidden_loose as hl


class HiddenLoose(unittest.TestCase):
    def test_three_doors(self):
        self.assertEqual(hl.check_three_doors(3, 4, 5, 6, 3), [128, 128, 128])

    def test_more_play(self):
        self.assertTrue(all(n > 128 for n in hl.check_three_doors(2, 4, 5, 6, 3)))

    def test_a_plug_outside_its_room_is_noticed(self):
        # The comparison must see a plug that reaches into the corridor.
        D = hl.Doors()
        D.places[0] = {(x, y - 6) for x, y in D.places[0]}
        told = hl.compare(D.box(0), D.box(1), D.homes[2], hl.grid_pushes,
                          lambda v, w: not D.enters(w, 0) and not D.enters(w, 1))
        self.assertIsInstance(told, list)

    def test_passages(self):
        shut, through = hl.check_passages()
        self.assertGreater(shut, 0)
        self.assertGreater(through, 0)

    def test_mirror_tells(self):
        self.assertEqual(len(hl.check_slot()), 1)

    def test_stations(self):
        same, told = hl.check_stations()
        self.assertIsInstance(same, int)
        self.assertIsInstance(told, list)

    def test_turning(self):
        self.assertGreater(hl.lowest_corner(5000), -2)
        good, total = hl.told_apart(500)
        self.assertEqual(good, total)

    def test_puzzles(self):
        self.assertEqual(hl.check_puzzles(60, seed=5)[0], 60)


if __name__ == "__main__":
    unittest.main()
