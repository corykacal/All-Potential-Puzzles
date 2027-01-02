"""Checks of the prices in research/departure/second_try.md.

Run from the project root with `python -B lab/test_second_try.py`. About ten seconds.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from second_try import prefix_gaps, stack, turning_price

TWO = [(0,), ("c",)]
PATH = [(0, "c"), ("c", "d")]
LONG = (Q(3, 4), Q(1, 4), Q(1, 8))


def price(stops):
    """Coordinate variation of a play given by its corners (x, h, k, q, {label: mass})."""
    total = Q(0)
    for a, b in zip(stops, stops[1:]):
        total += sum(abs(s-t) for s, t in zip(a[:4], b[:4]))
        total += sum(abs(a[4].get(v, 0)-b[4].get(v, 0)) for v in set(a[4]) | set(b[4]))
    return total


def on(label, reading, q):
    w, p = 2*min(q, 1-q), min(Q(1), 2*(1-q))
    f = sum(c*reading[v] for v, c in label.items())
    return (Q(0), p*f, p*(1-f), q, {v: w*c for v, c in label.items()})


def play(legs, reading):
    """Legs (label, progress values) at constant label, starting at preset one."""
    stops = [(Q(1), Q(1), Q(0), Q(0), {}), (Q(0), Q(1), Q(0), Q(0), {})]
    for label, values in legs:
        stops += [on(label, reading, Q(q)) for q in values]
    return price(stops)


class SecondTry(unittest.TestCase):
    def test_chosen_prefix_is_cheapest(self):
        q, h, t = Q(1, 4), Q(1, 2), Q(3, 4)
        for marks, cones, preset, n in [
                ([0, q, t, 1], [(TWO, q, t)], t, 6),
                ([0, q, t, 1], [(PATH, q, t)], t, 5),
                ([0, q, h, t, 1], [(TWO, q, t)], t, 6),
                ([0, q, h, 1], [(TWO, q, h)], t, 8),
                ([0, q, h, 1], [(PATH, q, h)], t, 6),
                ([0, h, 1], [(PATH, 0, 1)], Q(1), 5)]:
            checked, cheaper, different = prefix_gaps(*stack(marks, cones), preset, n)
            self.assertGreater(checked, 90)
            self.assertEqual((cheaper, different), (0, 0))

    def test_top_turn(self):
        for n in (8, 12):
            for drop in range(1, n//2+1):
                self.assertGreaterEqual(turning_price(LONG, n, drop), 13+Q(drop, n)*(1-2*LONG[1]))
        self.assertEqual(turning_price(LONG, 8, 1), 13+Q(1, 16))
        # With a high second mark, or with fewer marks, an early turn is cheaper than 13.
        self.assertLess(turning_price((Q(3, 4), Q(5, 8), Q(1, 8)), 8, 1), 13)
        self.assertLess(turning_price((Q(1, 2), Q(1, 8)), 8, 1), 13)
        self.assertLess(turning_price((), 8, 1), 13)

    def test_loop_prices(self):
        marks = [Q(0), *sorted(LONG), Q(1)]
        reading, _ = stack(marks, [])
        reading["c"] = Q(1)

        def spine(r):
            lo = max(m for m in marks[:-1] if m <= r)
            hi = marks[marks.index(lo)+1]
            s = (r-lo)/(hi-lo)
            return {k: v for k, v in {("s", lo): 1-s, ("s", hi): s}.items() if v}

        up, down, peak = (0, Q(1, 2), 1), (1, Q(1, 2), 0), {("s", Q(1)): Q(1)}
        for i in range(33):
            r = Q(i, 32)
            self.assertEqual(play([(peak, up), (spine(r), down),
                                   ({("s", Q(0)): 1-r, "c": r}, up)], reading), 13)
        for i in range(1, 32):
            q = Q(i, 32)
            rise = (0, min(q, Q(1, 2)), q)
            self.assertLess(play([(peak, rise + rise[::-1]), ({"c": Q(1)}, up)], reading), 13)
            low = (1, max(q, Q(1, 2)), q)
            self.assertLess(play([(peak, up), ({("s", Q(0)): Q(1)}, low + low[::-1])], reading), 13)

    def test_shrinking_at_fixed_labels_costs_more_first(self):
        # Bare slider, preset 1/10. The first attempt passes halfway by 3/100 and
        # drops label weight there, then falls to progress 1/20 before the exit.
        reading, peak, low = {0: Q(0), 1: Q(1)}, Q(3, 100), Q(1, 20)
        first = {0: Q(9, 10), 1: Q(1, 10)}
        leg = []
        for i in range(61):
            lost = 2*peak*Q(i, 60)
            leg.append((Q(1, 2)+lost/2, {0: first[0]/(1-lost), 1: (first[1]-lost)/(1-lost)}))

        def shrunk(scale):
            stops = [(Q(1), Q(1, 10), Q(9, 10), Q(0), {}), on(first, reading, Q(0))]
            tries = leg+leg[::-1]+[(low, first)]
            heights = [(q*scale, u) for q, u in tries]
            stops += [on(u, reading, q) for q, u in heights]
            stops += [on(first, reading, q) for q in (low, Q(1, 2), Q(1))]
            return price(stops)

        self.assertEqual(shrunk(Q(1)), 8)
        self.assertGreater(shrunk(1-2*peak), 8+Q(1, 20))
        self.assertLess(shrunk(Q(1, 2)), 7)


if __name__ == "__main__":
    unittest.main()
