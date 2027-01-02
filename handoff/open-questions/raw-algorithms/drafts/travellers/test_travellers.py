"""Tests for travellers.py, with broken constructions that the checks must reject."""
from itertools import product
import random
import unittest

if __package__:
    from . import travellers as T
else:
    import travellers as T

TWO_TOGGLE = T.tunnel_device([{0: 1}, {0: 1}])      # two lanes, both turn round at every use
LOCKING = T.tunnel_device([{0: 1}, {0: 2}])         # entering one lane blocks the other


class Travellers(unittest.TestCase):
    def test_cut_rule(self):
        rng = random.Random(3)
        self.assertTrue(T.check_cut_rule(rng, 60))
        net = T.turnstile_network([(0, 2, 2, 1), (2, 1, 1, 3)])
        self.assertTrue(T.same_trips(net, T.single(T.turnstile(1, 1), (0, 1), 1)))
        self.assertFalse(T.same_trips(net, T.single(T.turnstile(2, 1), (0, 1), 1)))
        self.assertFalse(T.same_trips(net, T.single(T.turnstile(1, 2), (0, 1), 2)))

    def test_boxes(self):
        for k, m in product(range(1, 7), range(13)):
            self.assertEqual(T.builds([(k, 0)], m, 0), m % k == 0)
        ok, found, _ = T.check_box_rule([(1, 0)], 4)
        self.assertTrue(ok)
        self.assertEqual(found, {(p, q) for p in range(5) for q in range(5-p)})
        self.assertFalse(T.builds([(1, 1)], 1, 0))
        # a long stop is never made from shorter ones, yet all shorter ones come from it
        for n in range(1, 6):
            self.assertFalse(T.builds([(i, 1) for i in range(1, n+1)], n+1, 1))
            self.assertTrue(all(T.builds([(n, 1)], i, 1) for i in range(1, n+1)))

    def test_universal_doors(self):
        rng = random.Random(5)
        devices = [(TWO_TOGGLE, 4), (LOCKING, 4)]
        devices += [(T.random_device(rng, 2, 3, 3), 3) for _ in range(15)]
        for device, k in devices:
            plain = T.single(device, range(k))
            safe = T.from_treadles(device, range(k))
            self.assertTrue(T.same_trips(plain, safe))
            self.assertEqual(T.traps(safe), 0)
            self.assertTrue(T.same_trips(plain, T.from_self_closing(device, range(k))))
        self.assertGreater(T.traps(T.from_self_closing(LOCKING, range(4))), 0)
        # leave out the treadle that closes: the copy must be rejected
        broken = T.from_treadles(LOCKING, range(4))
        broken.at = {p: [(i, s, q, 1 if (s, t) == (1, 0) else t) for i, s, q, t in v]
                     for p, v in broken.at.items()}
        self.assertFalse(T.same_trips(T.single(LOCKING, range(4)), broken))

    def test_sizes(self):
        device = [(0, 0, 1, 1), (1, 2, 3, 0), (1, 3, 2, 1)]     # used pairs 1 and 2, three trips
        net = T.from_treadles(device, range(4))
        self.assertEqual(len(net.start), 3 + 2*3)
        dist = net.walk(0, tuple(net.start))
        self.assertEqual(min(d for (p, _), d in dist.items() if p == 1), 7 + 1 + 2)
        net = T.from_self_closing(device, range(4))
        self.assertEqual(len(net.start), 2 + 2*3)
        dist = net.walk(0, tuple(net.start))
        self.assertEqual(min(d for (p, _), d in dist.items() if p == 1), 6)

    def test_zones(self):
        self.assertTrue(T.interacting(TWO_TOGGLE) and T.interacting(LOCKING))
        kinds = set()
        for a, b in product(T.partial_injections(2), repeat=2):
            d = T.tunnel_device([a, b])
            if not T.independent(d):
                kinds.add("all")
                self.assertTrue(T.interacting(d))
                continue
            names = {"nothing" if 0 not in m else "toggle" if m[0] == 1 and 1 not in m
                     else "corridor" for m in (a, b) if 0 in m}
            back = {"toggle" for m in (a, b) if 0 not in m and 1 in m and m[1] == 0}
            kinds.add("+".join(sorted(names | back)) or "nothing")
        self.assertEqual(kinds, {"nothing", "corridor", "toggle", "corridor+toggle", "all"})
        self.assertIsNone(T.delayed(3))
        a, b = T.delayed(4)
        d = T.tunnel_device([a, b])
        self.assertFalse(T.interacting(d) or T.independent(d))

    def test_remote_control(self):
        net = T.Network(range(4))
        net.add(LOCKING, range(4))
        self.assertGreater(T.remote_control(net, range(4))[1], 0)
        a, b = T.delayed(4)
        net = T.Network(range(5))
        net.add(T.tunnel_device([a, b]), (0, 1, 2, 3))
        net.add(T.tunnel_device([a, b]), (1, 4, 3, 0))
        self.assertEqual(T.remote_control(net, range(5))[1], 0)

    def test_switch_puzzles(self):
        for mask in range(1, 256):
            legal = {x for i, x in enumerate(product((0, 1), repeat=3)) if mask >> i & 1}
            self.assertTrue(T.check_switch_maze(3, legal))


if __name__ == "__main__":
    unittest.main()
