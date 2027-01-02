"""Check the machine with one one-way element, its limits, and small boxes of turning shafts with a pawl."""
import random
import unittest

if __package__:
    from .one_ratchet import (ALL, ONE_WAY, check, loose_wheel, report, rules, turning, wheel, zones)
else:
    from one_ratchet import (ALL, ONE_WAY, check, loose_wheel, report, rules, turning, wheel, zones)


class OneRatchet(unittest.TestCase):
    def test_every_ratchet_with_one_closed_gap(self):
        gates, out = ONE_WAY
        for stops in (3, 4, 5):
            z = dict(enumerate(zones(stops)))
            for mask in range(1 << (stops - 1)):
                free = [i + 1 for i in range(stops - 1) if mask >> i & 1]
                self.assertEqual(check(1, gates, out, wheel(stops, free), z), 'ok')
                self.assertEqual(check(1, gates, out, wheel(stops, free + [0]), z),
                                 'a play makes a step that is no move')
                self.assertEqual(check(1, gates, out, wheel(stops, free + [0]), z, True), 'ok')

    def test_two_stops_fail(self):
        gates, out = ONE_WAY
        self.assertNotEqual(check(1, gates, out, wheel(2), {0: 'a', 1: 'b'}), 'ok')
        self.assertEqual(check(1, *ALL, wheel(2), {0: 'a', 1: 'b'}), 'ok')

    def test_play_needs_as_many_blank_stops(self):
        gates, out = ONE_WAY
        for slack in (1, 2, 3):
            for blank in range(slack + 2):
                stops = blank + 3
                z = {(t, s): zones(stops, blank)[t] for t in range(stops) for s in range(slack + 1)}
                got = check(1, gates, out, loose_wheel(stops, slack), z)
                self.assertEqual(got == 'ok', blank >= slack, (slack, blank))

    def test_size(self):
        for n in (1, 2, 5):
            gates = [(('x', 0), ('y', 0))] + [(('g', k), ('x', 0)) for k in range(4)]
            F = rules(n, gates, ('g', 4))
            self.assertEqual(len(F), 6 * n + 3 * len(gates) + 3)
            self.assertTrue(all(len(c) <= 3 for c in F))

    def test_report_runs(self):
        self.assertTrue(report())

    def test_turning_shafts_with_a_pawl(self):
        rng = random.Random(5)
        different = 0
        for trial in range(40):
            places = [3] + [2] * rng.choice((0, 1, 1))
            count = 1 if len(places) == 2 else rng.choice((1, 2))
            F = []
            for _ in range(count):
                named = rng.sample(range(len(places)), rng.randint(1, len(places)))
                F.append([(i, frozenset(rng.sample(range(places[i]), rng.randint(1, places[i] - 1))))
                          for i in named])
            a, b = turning(places, F, True)
            self.assertEqual(a, b, (places, F))
            different += b != turning(places, F, False)[1]
        self.assertGreater(different, 5)


if __name__ == '__main__':
    unittest.main()
