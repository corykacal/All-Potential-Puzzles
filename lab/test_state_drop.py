"""Check the state saving obtained by lengthening every shortest word."""
from itertools import product
import unittest

if __package__:
    from .solution_size import from_blocks, plan, width
    from .tilt_board import distances
    from .tilt_depth import compile_maze, slide
else:
    from solution_size import from_blocks, plan, width
    from tilt_board import distances
    from tilt_depth import compile_maze, slide


class StateDrop(unittest.TestCase):
    def test_two_powers(self):
        for p, r, m in ((7, 3, 6), (31, 5, 22)):
            self.assertTrue(all(width(p**j) == j*r for j in range(1, m)))
            self.assertEqual(width(p**m), m*r-1)
            for parts, d, states in [((p**m,), m*r-1, 2*m*r-2), ((p,)*m, m*r, 2*m*r+1-m)]:
                table, _ = from_blocks(parts)
                self.assertEqual(len(table), states)
                maze = compile_maze(table)
                free = maze.cells()
                physical = distances(maze.pads[0], lambda q: (
                    (a, slide(free, q, a)) for a in (1, -1, 2, -2, 3, -3)))
                self.assertEqual(physical[maze.pads[-1]][:2], (6*d, p**m))
                if p == 7:
                    self.assertEqual(plan(d, p**m)[0], states)

    def test_cuts(self):
        # All 32 choices of which gaps between six sevens to split.
        options = []
        for cuts in product((False, True), repeat=5):
            parts = [7]
            for separate in cuts:
                if separate:
                    parts.append(7)
                else:
                    parts[-1] *= 7
            options.append((sum(map(width, parts)), len(parts)))
        self.assertEqual([x for x in options if x[0] <= 17], [(17, 1)])
        self.assertEqual(min(19+d-b for d, b in options if d <= 18), 31)

    def test_power_padding(self):
        for d in range(1, 9):
            for c in range(1, 2**d+1):
                self.assertEqual(plan(d+1, 2*c)[0], plan(d, c)[0]+1)

    def test_invalid(self):
        for parts in [(), (0,), (2, -1), (4, 1.5)]:
            with self.assertRaises(ValueError):
                from_blocks(parts)


if __name__ == '__main__':
    unittest.main()
