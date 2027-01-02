"""Check the crossed shafts: fans as solids, the whole search, tolerances, assembly."""
import random
import unittest
from itertools import product

import numpy as np

if __package__:
    from .crossed_shafts import PUZZLES, Box, Sizes, clearances, gap, parts, reserve, search, top, touch
else:
    from crossed_shafts import PUZZLES, Box, Sizes, clearances, gap, parts, reserve, search, top, touch


def cloud(xs, ys, zs):
    return np.stack(np.meshgrid(xs, ys, zs, indexing="ij"), -1).reshape(-1, 3)


def inside(shaft, turn, points, raised=0.0, off=0.0):
    """Which points lie in the solid. It uses only the exported part, not the contact formula."""
    low = shaft["along"] == "x"
    a, b = (0, 1) if low else (1, 0)
    along = points[:, a]
    side = points[:, b] - shaft["line"]["y" if low else "x"]
    up = points[:, 2] - shaft["line"]["z"] - raised
    radius = np.hypot(side, up)
    angle = np.degrees(np.arctan2(side, up if low else -up)) - turn
    hit = (radius <= shaft["radius"]) & (shaft["start"] <= along) & (along <= shaft["end"])
    for fan in shaft["fans"]:
        near = (abs(along - fan["center"]) <= fan["thickness"] / 2) & (radius <= fan["radius"])
        for p, q in fan["degrees"]:
            hit |= near & ((angle - p + off) % 360 <= q - p + 2 * off)
    return hit


def pose_fits(box, turns):
    n = len(box.places)
    return not any(touch(gap(turns[i], low), gap(turns[n + r], high), box.sizes)
                   for i, r, low, high in box.crossings())


class CrossedShaftTests(unittest.TestCase):
    def test_contact_is_almost_a_product_of_arcs(self):
        for name in ("not_all", "gate", "two_dials"):
            box = Box(*PUZZLES[name])
            grow = box.sizes.grow()
            for _, _, low, high in box.crossings():
                for a, b in product(range(0, 360, 3), repeat=2):
                    g, h = gap(a, low), gap(b, high)
                    hit = touch(g, h, box.sizes)
                    self.assertLessEqual(g == h == 0, hit)
                    self.assertLessEqual(hit, g < grow and h < grow)

    def test_contact_formula_against_solids(self):
        box = Box(*PUZZLES["not_all"])
        listed = parts(box)
        w = box.sizes.thick / 2
        line = cloud(np.linspace(-w, w, 9), np.linspace(-w, w, 9), np.arange(-4, 24.01, 0.25))
        turns = range(0, 360, 4)
        low = np.array([inside(listed["lower"][0], t, line) for t in turns], dtype=np.float32)
        high = np.array([inside(listed["upper"][0], t, line) for t in turns], dtype=np.float32)
        common = low @ high.T
        _, _, arcs, rule_arcs = next(box.crossings())
        thinner = Sizes(height=20.8)
        for (a, s), (b, t) in product(enumerate(turns), repeat=2):
            g, h = gap(s, arcs), gap(t, rule_arcs)
            self.assertLessEqual(common[a, b] > 0, touch(g, h, box.sizes))
            self.assertLessEqual(touch(g, h, thinner), common[a, b] > 0)

    def test_parts_of_other_crossings_never_meet(self):
        rng = random.Random(1)
        box = Box(*PUZZLES["two_dials"])
        listed = parts(box)
        shafts = listed["lower"] + listed["upper"]
        walls = listed["walls"]
        whole = cloud(np.arange(walls["x"][1], walls["x"][2] + 1, 1.0),
                      np.arange(walls["y"][1], walls["y"][2] + 1, 1.0), np.arange(-14, 35, 1.0))
        for _ in range(25):
            turns = [rng.uniform(0, 360) for _ in shafts]
            if pose_fits(box, turns):
                raised = rng.choice([0, 0.5, 3, 8, 15])   # lift the upper layer straight up
            else:
                raised = None
            count = np.zeros(len(whole), dtype=int)
            for shaft, t in zip(shafts, turns):
                up = raised if raised and shaft["along"] == "y" else 0
                count += inside(shaft, t, whole, up)
            if raised is None:
                # the only common points lie in the columns of the crossings
                bad = whole[count > 1]
                for shaft_x in bad[:, 0]:
                    self.assertLessEqual(abs(shaft_x - 28 * round(shaft_x / 28)), 1)
                for shaft_y in bad[:, 1]:
                    self.assertLessEqual(abs(shaft_y - 28 * round(shaft_y / 28)), 1)
            else:
                self.assertLessEqual(count.max(), 1)
        self.assertGreater(min(clearances(box.sizes).values()), 0)

    def test_whole_box_plays_the_rules(self):
        for name in PUZZLES:
            box = Box(*PUZZLES[name])
            for start in box.settings():
                best, _ = search(box, start)
                self.assertEqual(best, box.distances(start), (name, start))
        best, _ = search(Box(*PUZZLES["cam_bank"]), (0, 0, 0, 0))
        self.assertEqual(best[1, 1, 0, 0], 6)

    def test_random_rules(self):
        rng = random.Random(5)
        for _ in range(60):
            places = [rng.choice([2, 2, 3, 4]) for _ in range(3)]
            rules = [[(i, set(rng.sample(range(places[i]), rng.randint(1, places[i] - 1))))
                      for i in rng.sample(range(3), rng.randint(1, 3))] for _ in range(rng.randint(1, 3))]
            box = Box(places, rules)
            for start in box.settings()[:2]:
                self.assertEqual(search(box, start)[0], box.distances(start))

    def test_every_pose_on_a_grid(self):
        """All poses of whole boxes on a grid, from a random pose that fits. One step turns one
        shaft by 15 degrees or changes the record. Thick fans, no use of the cells of `search`."""
        rng = random.Random(11)
        step, n = 15, 24
        for _ in range(12):
            places = [rng.choice([2, 2, 3, 4]) for _ in range(2)]
            box = Box(places, [[(i, set(rng.sample(range(places[i]), rng.randint(1, places[i] - 1))))
                                for i in rng.sample(range(2), rng.choice([1, 2, 2]))] for _ in range(2)])
            hits = [(i, 2 + r, [[touch(gap(a * step, low), gap(b * step, high), box.sizes)
                                 for b in range(n)] for a in range(n)]) for i, r, low, high in box.crossings()]
            fits = {p for p in product(range(n), repeat=4) if not any(t[p[i]][p[j]] for i, j, t in hits)}
            shown = [[{v for v in range(q) if gap(a * step, [(360 * v / q, box.sizes.switch_half(q))]) == 0}
                      for a in range(n)] for q in places]
            if not fits:
                self.assertEqual(box.settings(), [])
                continue
            first = rng.choice(sorted(fits))
            record = tuple(min(shown[i][first[i]]) for i in range(2))
            dist, layer = {(first, record): 0}, [(first, record)]
            while layer:
                later = []
                for pose, x in layer:          # grows while poses with the same record are added
                    d = dist[pose, x]
                    for j in range(4):
                        for e in (1, -1):
                            new = pose[:j] + ((pose[j] + e) % n,) + pose[j + 1:]
                            if new in fits and (new, x) not in dist and (j > 1 or x[j] in shown[j][new[j]]):
                                dist[new, x] = d
                                layer.append((new, x))
                    later += [(pose, x[:i] + (v,) + x[i + 1:], d + 1) for i in range(2) for v in shown[i][pose[i]]]
                layer = []
                for pose, x, d in later:
                    if (pose, x) not in dist:
                        dist[pose, x] = d
                        layer.append((pose, x))
            plain = box.distances(record)
            for pose in fits:
                for x in product(shown[0][pose[0]], shown[1][pose[1]]):
                    self.assertTrue(box.legal(x))
                    self.assertEqual(dist.get((pose, x)), plain.get(x))

    def test_solids_turning_together(self):
        """Many shafts turn at once. Whatever an observer may write down stays legal."""
        rng = random.Random(3)
        for name in ("not_all", "six_ring", "cam_bank", "two_dials"):
            box = Box(*PUZZLES[name])
            n = len(box.places)
            x = box.settings()[0]
            turns = [360 * v / q for v, q in zip(x, box.places)]
            for rule in box.rules:
                turns.append(120 * next(k for k, (i, a) in enumerate(rule) if x[i] in a))
            self.assertTrue(pose_fits(box, turns))
            seen = set()
            speed = [0.0] * len(turns)
            for step in range(6000):
                if step % 25 == 0:
                    speed = [rng.choice([0, 0, rng.uniform(-6, 6)]) for _ in turns]
                for group in (range(len(turns)), *([j] for j in range(len(turns)))):
                    new = [t + speed[j] * (j in group) for j, t in enumerate(turns)]
                    if pose_fits(box, new):
                        turns = new
                        break
                shown = [[v for v in range(q) if gap(turns[i], [(360 * v / q, box.sizes.switch_half(q))]) == 0]
                         for i, q in enumerate(box.places)]
                for reading in product(*shown):
                    self.assertTrue(box.legal(reading))
                    seen.add(reading)
            self.assertGreater(len(seen), 1)

    def test_play_and_angle_errors(self):
        """Shift and tip the parts of one crossing by up to `play`, and move every fan edge."""
        rng = np.random.default_rng(7)
        box = Box(*PUZZLES["not_all"])
        s, play = box.sizes, 0.25
        off = reserve(box, play) - 0.01
        self.assertGreater(off, 20)
        w = s.thick / 2 + 2 * play
        column = cloud(np.linspace(-w, w, 13), np.linspace(-w, w, 13), np.arange(0, 20.01, 0.25))
        listed = parts(box)
        low, high = listed["lower"][0], listed["upper"][0]

        def moved(points, centre):
            # a small turn about a random axis and a shift, together at most `play` within the fan
            axis, shift = rng.normal(size=(2, 3))
            axis *= 0.5 * play / (s.reach + 1) / np.linalg.norm(axis)
            shift *= 0.5 * play / np.linalg.norm(shift)
            return points + np.cross(axis, points - centre) + shift

        for _ in range(150):
            a, b = rng.uniform(0, 360, 2)
            e, f = rng.uniform(-off, off, 2)
            one = inside(low, a, moved(column, [0, 0, 0]), off=e)
            two = inside(high, b, moved(column, [0, 0, s.height]), off=f)
            hit = bool((one & two).any())
            switch_shows = [abs((a - c + 180) % 360 - 180) for c in (0, 180)]
            wish = abs((b + 180) % 360 - 180)
            if switch_shows[1] <= 90 and wish <= 60:   # wrong side, and the rule needs this wish
                self.assertTrue(hit)
            if switch_shows[0] == 0 or wish >= 120:
                self.assertFalse(hit)
        # the resting poses of the other parts never touch
        for a, b in ((0, 0), (0, 77), (180, 120), (33, 240), (180, 180)):
            for _ in range(20):
                e, f = rng.uniform(-off, off, 2)
                one = inside(low, a, moved(column, [0, 0, 0]), off=e)
                two = inside(high, b, moved(column, [0, 0, s.height]), off=f)
                self.assertFalse((one & two).any())

    def test_sizes_that_fail(self):
        self.assertLess(reserve(Box([2], [[1]], Sizes(rule_half=59))), 0)
        self.assertLess(reserve(Box([2], [[1]], Sizes(thick=12))), 0)
        self.assertLess(reserve(Box([2], [[1]], Sizes(reach=9.9)), 0.1), 0)
        self.assertEqual(top(0, Sizes()), 12)

    def test_short_rules_and_tautologies(self):
        box = Box([2, 2], [[1], [1, 2], [2, -2, 1]])
        self.assertEqual(len(box.rules), 2)
        self.assertEqual(len(box.always), 1)
        full = parts(box)["upper"][0]["fans"][0]["degrees"]
        self.assertEqual(full, [[0, 360]])
        with self.assertRaises(ValueError):
            Box([2], [[]])


if __name__ == "__main__":
    unittest.main()
