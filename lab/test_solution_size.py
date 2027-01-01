"""Compare all small block languages and both physical manifestations."""
from collections import Counter
from itertools import product
import unittest

if __package__:
    from .solution_size import audit, compile_both, max_odd, plan, program, spectrum
    from .test_round_compiler import meters
    from .tilt_board import distances
else:
    from solution_size import audit, compile_both, max_odd, plan, program, spectrum
    from test_round_compiler import meters
    from tilt_board import distances


def residuals(d, mask):
    """Nonempty sets of remaining suffixes, encoded by contiguous bitmap runs."""
    total = 0
    for i in range(d+1):
        block = 2**(d-i)
        kinds = {(mask >> (j*block)) & ((1 << block)-1) for j in range(2**i)}
        total += len(kinds-{0})
    return total


class SolutionSize(unittest.TestCase):
    def test_all_languages(self):
        for d in range(1, 5):
            best = {}
            for language in range(1, 1 << (2**d)):
                k = language.bit_count()
                best[k] = min(best.get(k, 2**(d+1)), residuals(d, language))
            self.assertEqual(best, {k: plan(d, k)[0] for k in range(1, 2**d+1)})
        self.assertEqual(residuals(4, 2**9-1), 8)
        self.assertEqual(plan(4, 9), (7, (3, 3)))

    def test_extra_letter(self):
        self.assertEqual((plan(4, 15)[0], plan(5, 15)[0]), (8, 9))
        self.assertEqual(plan(5, 27), (10, (27,)))
        self.assertEqual(plan(6, 27), (10, (3, 3, 3)))

    def test_table(self):
        for d in range(1, 11):
            for k in range(1, 2**d+1):
                table, edges = program(d, k)
                found = distances(0, lambda p: enumerate(table[p]))
                self.assertEqual(found[len(table)-1][:2], (d, k))
                self.assertEqual(len(table), len(found))
                self.assertEqual(sum(spectrum(len(table), edges)), k)

    def test_odd_capacity(self):
        for d in range(1, 12):
            opts = {k: plan(d, k)[0] for k in range(1, 2**d, 2)}
            for h in range(d+1):
                self.assertEqual(max_odd(d, h), max(k for k, v in opts.items() if v <= d+1+h))

    def test_physical_implementations(self):
        for d, k in [(d, k) for d in range(1, 5) for k in range(1, 2**d+1)]+[(6, 49)]:
            maze, board, edges = compile_both(d, k)
            self.assertEqual(audit(maze)[:2], (11*d, k))
            n = len(maze.states)
            self.assertEqual(len(board.boxes), n+15*len(edges)+2)
            table, _ = program(d, k)
            hist = Counter()
            for bits in product((0, 1), repeat=d):
                v, indices = 0, []
                for bit in bits:
                    u, v = v, table[v][bit]
                    if not v:
                        break
                    indices.append(edges.index((u, v, bit)))
                if v == n-1:
                    hist[sum(bits)] += 1
                    triple = meters(board, indices, (board.width/3,)*3)
                    delta = tuple(t-b for t, b in zip(triple, board.costs))
                    self.assertEqual(delta, (2*bits.count(0), 2*bits.count(1), 0))
            self.assertEqual(sum(hist.values()), k)
            self.assertEqual(tuple(hist[i] for i in range(d+1)), spectrum(n, edges))

    def test_invalid(self):
        for d, k in ((0, 1), (4, 0), (3, 9), (-2, 3), (3, 2.5)):
            with self.assertRaises(ValueError):
                plan(d, k)


if __name__ == '__main__':
    unittest.main()
