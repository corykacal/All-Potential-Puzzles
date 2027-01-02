"""Checks for research/travel/fold_tip_over.md. Under a minute, standard library only."""
from math import pi
import random
import unittest

from lab import fold_tip_over as tip


class FoldTipOver(unittest.TestCase):
    def test_timed_plays_of_two_links(self):
        turns = lambda *links: {e: 1 for i in links for s in (8, -8) for e in [(s, 0) if i == 0 else (0, s)]}
        cases = (
            (tip.tip_clear, (1, .7), 1.1, (0, 0, 4, 1), turns(0, 1)),
            (tip.whole_clear, (1, .7), 1.1, (0, 0, 2, 2), turns(0)),
            (tip.tip_clear, (1, .7), .99, (0, 2, 1, 1), turns(0, 1)),
            (tip.whole_clear, (1, .7), .99, (0, 2, 2, 2), turns(0)),
            (tip.tip_clear, (.7, .9), 1.1, (0, 0, 4, 1), turns(0, 1)),
            (tip.whole_clear, (.7, .9), 1.1, (0, 0, 6, 2), turns(0)),
        )
        for rule, lengths, a, counts, full in cases:
            for bend, count in enumerate(counts, 1):
                found, _ = tip.lattice_plays(rule(lengths, a), 4, 3, 2, bend)
                want = {(0, 0): count} if count else {}
                if bend == 4:
                    want.update(full)
                self.assertEqual(found, want)

    def test_three_links_against_directions(self):
        rng = random.Random(7)
        done = {"tip": 0, "whole": 0}
        while min(done.values()) < 25:
            lengths = [rng.uniform(.1, 1) for _ in range(3)]
            a, b = rng.uniform(.1, 1.5), rng.uniform(pi / 2, 3.1)
            kind = "whole" if lengths[2] < a < lengths[1] + lengths[2] else "tip"
            if kind == "whole":
                times, rule = tip.whole_times(lengths, a), tip.whole_clear
                near = [t for part in times for t in part.values()]
                cells = tip.whole_model(times, b)
            else:
                times, rule = tip.tip_times(lengths, a), tip.tip_clear
                near = list(times.values())
                cells = tip.signed(times, b)
            if not cells or any(t is not None and abs(t - b) < .03 for t in near):
                continue
            if kind == "tip" and any(abs(tip.least_drop([lengths[i] for i in s], b) - a) < .01 for s in times):
                continue
            done[kind] += 1
            self.assertEqual(tip.trim(tip.betti(cells), 3),
                             tip.trim(tip.direction_betti(3, rule(lengths, a), b, 36), 3))

    def test_closed_forms_for_two_links(self):
        rng = random.Random(8)
        for _ in range(60):
            body, last = rng.uniform(.2, 1), rng.uniform(.2, 1)
            a = last + rng.uniform(.01, .9) * min(body, last)
            _, flat, filled = tip.whole_times((body, last), a)
            time, extra = tip.flat_first(body, last, a)
            self.assertAlmostEqual(flat[0,], time, places=7)
            self.assertEqual(tip.first_extra((body, last), a) is not None, extra)
            if extra and filled[0,] is not None:
                self.assertAlmostEqual(filled[0,], tip.two_link_edge(body, last, a), places=6)
                self.assertLess(flat[0,], filled[0,])

    def test_printed_examples(self):
        unit = (1, 1, 1)
        self.assertIsNone(tip.first_extra((*unit, 1 / 20), 1 / 8))
        self.assertAlmostEqual(tip.first_extra((*unit, .12), 1 / 8), 1.670838, places=5)
        self.assertAlmostEqual(tip.tip_times((*unit, .12), 1 / 8)[3,], 1.612475, places=5)


if __name__ == "__main__":
    unittest.main()
