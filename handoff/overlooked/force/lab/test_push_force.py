"""Checks the formulas of push_force.py against a linear program that knows only contact points, friction and balance."""
from math import atan, atan2, cos, degrees, hypot, inf, radians, sin, tan
from random import Random
import unittest

try:
    import scipy  # noqa: F401
except ImportError:
    scipy = None
if __package__:
    from . import push_force as F
else:
    import push_force as F


def same(a, b):
    return a == b or (inf not in (a, b) and abs(a - b) <= 1e-6 * max(1, abs(b)))


class Formulas(unittest.TestCase):
    def test_grip_is_the_distance_of_the_corners_of_a_leaning_part(self):
        pick = Random(1)
        for _ in range(200):
            length, width, gap = pick.uniform(5, 50), pick.uniform(2, 60), pick.uniform(.05, .6)
            for kind, inner, outer in (("block", width, width + 2 * gap), ("sleeve", width + 2 * gap, width)):
                # A rectangle of this length, as wide as the short part is. It leans until its height is the other width.
                low, high = (0.0, atan2(length, inner)) if kind == "block" else (-atan2(length, inner), 0.0)
                far = lambda t: inner * cos(t) + length * abs(sin(t)) if kind == "block" else inner * cos(t) - length * abs(sin(t))
                if kind == "block" and far(high) < outer:
                    self.assertEqual(F.grip(length, width, gap, kind), 0)
                    continue
                for _ in range(80):
                    mid = (low + high) / 2
                    low, high = ((mid, high) if far(mid) < outer else (low, mid))
                t = abs(low)
                along = length * cos(t) - inner * sin(t) if kind == "block" else length * cos(t) + inner * sin(t)
                self.assertTrue(same(along, F.grip(length, width, gap, kind)), (kind, along))
        self.assertEqual(F.grip(12, 40, .4, "drawer"), 12)

    def test_suggested_changes_are_just_enough(self):
        pick = Random(2)
        for _ in range(300):
            length, width, gap = pick.uniform(3, 40), pick.uniform(2, 60), pick.uniform(.05, .5)
            handle, u, kind = pick.uniform(1, 30), pick.uniform(.1, .7), pick.choice(("block", "sleeve", "drawer"))
            r = F.plate(length, width, handle, u, gap, kind=kind)
            if r["sure"]:
                self.assertEqual(F.plate(r["sure"] * 1.001, width, handle, u, gap, kind=kind)["verdict"], "moves")
            if r["move"] and F.grip(r["move"] * .999, width, gap, kind) > 0:
                self.assertEqual(F.plate(r["move"] * .999, width, handle, u, gap, kind=kind)["verdict"], "jams")
            if r["reach"]:
                self.assertEqual(F.plate(length, width, r["reach"] * 1.001, u, gap, kind=kind)["verdict"], "jams")
                self.assertNotEqual(F.plate(length, width, r["reach"] * .999, u, gap, kind=kind)["verdict"], "jams")

    def test_slope_is_the_known_tangent_and_work_is_never_saved(self):
        for u in (.1, .2, .25, .4, .5, .6, .8):
            phi, least = atan(u), F.work_factor(u)
            for a in range(1, 90):
                p = tan(radians(a))
                r, wanted = F.slope(p, 1, u), radians(a) + 2 * phi
                self.assertEqual(r == inf, wanted >= radians(90) - 1e-12 or p >= F.steepest(u))
                if r < inf:
                    self.assertTrue(same(r, tan(wanted)))
                    self.assertGreaterEqual(r / p, least * (1 - 1e-12))
            self.assertTrue(same(F.slope(1 - u, 1 + u, u) * (1 + u) / (1 - u), least))  # the best slope
            self.assertTrue(same(least, ((1 + u) / (1 - u)) ** 2))
            self.assertGreater(F.work_factor(u, guides=False), 1 + 2 * u)

    def test_both_ways_only_below_the_square_root_of_two_minus_one(self):
        both = lambda u: any(max(F.slope(p, 100, u), F.slope(100, p, u)) < inf for p in range(1, 400))
        self.assertTrue(both(.41))
        self.assertFalse(both(.415))

    def test_rows(self):
        self.assertEqual(F.row([1, 2, 3], 1), 6)
        self.assertEqual(F.row([1, 1, 1], 3), 13)
        self.assertEqual(F.row([2], inf), 2)
        self.assertEqual(F.row([2, 1], inf), inf)
        # The numbers of `three_at_two`, `two_at_three` and `one_at_four` in PushForce.lean and of the table in the note.
        self.assertEqual([F.most_parts(F.slope(1, 1, u), .5) for u in (.2, .3, .4)], [3, 2, 1])
        self.assertEqual([F.most_parts(F.slope(1, 1, u), .5) for u in (.25, .5, .6)], [3, 1, 1])
        self.assertEqual([F.most_parts(F.work_factor(u, guides=False), .5) for u in (.25, .5, .6)], [5, 3, 3])
        self.assertEqual([F.most_parts(F.work_factor(u), .5) for u in (.25, .5, .6)], [3, 2, 2])
        self.assertEqual(F.most_parts(1, .5), 22)
        self.assertEqual(F.tree((1, [(3, (1, [(3, (1, []))])), (3, (1, []))])), 1 + 3 * (1 + 3) + 3)

    def test_box(self):
        bar = dict(name="bar", length=60, width=20, handle=10, gap=.3)
        good = F.box([bar, dict(bar, name="cam", drives=[(3.0, (1.0, []))])], .5)
        self.assertTrue(good["free"])
        self.assertTrue(same(good["force"], 4 * F.plate(60, 20, 10, .5, .3)["ratio"]))
        bad = F.box([bar, dict(bar, name="far", handle=70), dict(bar, name="locked", drives=[(inf, (1.0, []))])], .5)
        self.assertFalse(bad["free"])
        self.assertEqual([name for name, _ in bad["bad"]], ["far", "locked"])

    def test_plates_on_rods(self):
        for rods in range(1, 9):
            r = F.plates_on_rods(3, rods, gap=0, friction=.2)
            self.assertEqual(r["verdict"], "jams")
            self.assertLessEqual(r["critical"], 1 / (8 * rods + 2))
            self.assertEqual(F.plates_on_rods(3, rods)["grip"], 0)  # printed, the plate has no guide at all

    def test_bars_guided_over_their_width(self):
        for u in (.3, .6, .95):
            r = F.plate(20.1, 20, 10, u, gap=0, load_at=10)
            self.assertEqual(r["verdict"], "moves")
            self.assertLessEqual(r["ratio"], (1 + u) / (1 - u))


@unittest.skipUnless(scipy, "needs scipy")
class AgainstTheLinearProgram(unittest.TestCase):
    def test_one_plate(self):
        pick, seen = Random(3), set()
        for _ in range(150):
            g, across = pick.uniform(3, 40), pick.uniform(1, 60)
            e, q, u = pick.uniform(0, 40), pick.uniform(0, 20), pick.uniform(.05, .7)
            r = F.plate(g, across, e, u, load_at=q)
            held, moving = F.plate_limit(g, across, e, u, 1, q), F.plate_limit(g, across, e, u, 1, q, sliding=True)
            seen.add(r["verdict"])
            self.assertTrue(same(held, r["ratio"] if r["verdict"] == "moves" else inf), (g, across, e, q, u, held))
            if r["ratio"] == inf:
                self.assertIsNone(moving)
            else:
                self.assertTrue(same(moving[0], r["ratio"]) and same(moving[1], r["ratio"]))
        self.assertEqual(seen, {"moves", "may stick", "jams"})

    def test_load_in_line_with_the_push_costs_nothing(self):
        self.assertTrue(same(F.plate_limit(20, 10, 8, .5, 1, -8), 1))

    def test_slope_with_a_push_outside_the_guide(self):
        pick = Random(4)
        for _ in range(150):
            u, a, ahead = pick.uniform(.05, .6), pick.uniform(5, 80), pick.uniform(-10, 10)
            k = F.leverage(ahead, 4, 8, u)
            self.assertTrue(same(F.row_limit([0, 1], u, 90 - a, ahead=ahead), F.slope(tan(radians(a)), 1, u, follower=k)))

    def test_work_at_any_turn(self):
        pick, locked = Random(5), 0
        for _ in range(150):
            turn, u = pick.uniform(10, 150), pick.uniform(.05, .6)
            face, best = pick.uniform(max(0, turn - 89), min(89, turn)), turn / 2 + degrees(atan(u))
            least = F.work_factor(u, turn)
            for a in (face, best):
                if not turn - 89.9 < a < 89.9:
                    continue
                push = F.row_limit([0, 1], u, a, turn, sliding=True)
                if push is None:  # no slow motion is possible
                    locked += 1
                    continue
                work = push * cos(radians(turn - a)) / cos(radians(a))
                self.assertGreaterEqual(work, least * (1 - 1e-9))
                if a == best:
                    self.assertTrue(same(work, least))
            if least == inf:
                self.assertIsNone(F.row_limit([0, 1], u, face, turn, sliding=True))
        self.assertGreater(locked, 10)

    def test_rows_of_parts(self):
        for u in (.1, .25, .4):
            r, w = F.slope(1, 1, u), F.work_factor(u, guides=False)
            for n in (2, 3, 4) if u == .25 else (2, 3):
                self.assertTrue(same(F.row_limit([1] * n, u), F.row([1] * n, r)))  # both neighbours press the same wall
                stairs = F.row_limit([1] * n, u, same=False)
                self.assertLessEqual(stairs, F.row([1] * n, r) * (1 + 1e-9))
                self.assertGreaterEqual(stairs, F.row([1] * n, w) * (1 - 1e-9))
        self.assertEqual(F.row_limit([1, 1], .5), inf)

    def test_a_part_without_air_can_be_held_at_any_friction(self):
        facing = [(0, None, (0, 1), (0, -1), .01), (0, None, (0, -1), (0, 1), .01)]
        self.assertEqual(F.largest_push(1, facing, [], (0, (0, 0), (1, 0))), inf)


if __name__ == "__main__":
    unittest.main()
