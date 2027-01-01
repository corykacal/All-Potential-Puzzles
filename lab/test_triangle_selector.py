"""Independent solid-intersection and motion checks for the translating selectors."""
from itertools import combinations, product
import unittest

if __package__:
    from .triangle_selector import EXAMPLE, geometry, lift
else:
    from triangle_selector import EXAMPLE, geometry, lift


def rectangle(xs, ys):
    return [(x, y) for x in xs for y in ys]


def hull(points):
    """Boundary of a convex sweep, in cyclic order."""
    def half(pts):
        out = []
        for x, y in pts:
            while len(out) > 1:
                u, v = out[-2]
                a, b = out[-1]
                if (a-u)*(y-v) > (b-v)*(x-u):
                    break
                out.pop()
            out.append((x, y))
        return out[:-1]

    pts = sorted(set(points))
    return half(pts) + half(reversed(pts))


def sweep(xy, z, offsets=((0, 0),), heights=(0,)):
    # The body translates either in the plane or vertically. Independent
    # horizontal and vertical sweeps would overestimate a slanted stroke.
    return (hull((x+u, y+v) for x, y in xy for u, v in offsets),
            (z[0]+min(heights), z[1]+max(heights)))


def overlap(a, b):
    """Separate, touch or penetrate as -1, 0 or 1 by the separating axes."""
    pa, za = a
    pb, zb = b
    margin = min(za[1], zb[1]) - max(za[0], zb[0])
    if margin < 0:
        return -1
    for poly in (pa, pb):
        for (x, y), (u, v) in zip(poly, poly[1:]+poly[:1]):
            # All sampled coordinates are small dyadic numbers, including
            # the exact equality cases. No fuzzy cutoff is needed.
            p = [(v-y)*i - (u-x)*j for i, j in pa]
            q = [(v-y)*i - (u-x)*j for i, j in pb]
            margin = min(margin, max(p)-min(q), max(q)-min(p))
            if margin < 0:
                return -1
    return int(margin > 0)


def tip_solid(tip, offsets):
    r = tip["side"]/2
    x, y = tip["center"]
    return sweep(rectangle((x-r, x+r), (y-r, y+r)), tip["z"], offsets)


def pad_solid(pad, heights):
    return sweep(pad["xy"], pad["z_at_low"], heights=heights)


def solids(data, layout, motions, strokes):
    """Yield body, intended contact address if any, and swept prism."""
    for selector, offsets in zip(layout["selectors"], motions):
        col = selector["plate"]
        owner = ("plate", col)
        yield owner, None, sweep(rectangle(selector["spine_x"], selector["spine_y"]),
                                 selector["spine_z"], offsets)
        for k, tip in enumerate(selector["tips"]):
            row = abs(data["plates"][col-1][k])
            yield owner, (col, row), tip_solid(tip, offsets)
    for pad in layout["pads"]:
        row = pad["bar"]
        yield ("bar", row), (pad["plate"], row), pad_solid(pad, strokes[row-1])

    # Carrier ends and external webs are unspecified. Extend both slabs
    # across and beyond the whole active array for the contact check.
    xs = (-16, layout["plate_pitch"]*(len(motions)+1))
    for row, heights in enumerate(strokes, 1):
        ys = [(row-1)*layout["bar_pitch"]+y for y in layout["carrier_local_y"]]
        for z in layout["carrier_z_at_low"]:
            yield ("bar", row), None, sweep(rectangle(xs, ys), z, heights=heights)


def contacts(parts, penetration_only=False):
    for (u, a, first), (v, b, second) in combinations(parts, 2):
        if u != v and overlap(first, second) >= (1 if penetration_only else 0):
            yield u, a, v, b


def corner_options(layout, heights):
    """Query physical clearance at each seat without reading any literals."""
    fixed = [pad_solid(p, (heights[p["bar"]-1],)) for p in layout["pads"]]
    return [{i for i, xy in enumerate(s["translation_hull"])
             if all(overlap(tip_solid(t, (xy,)), pad) <= 0
                    for t in s["tips"] for pad in fixed)}
            for s in layout["selectors"]]


class TriangleSelectorTests(unittest.TestCase):
    def test_pad_thresholds(self):
        # Cover the entire triangle on a half-mm mesh and straddle each
        # boundary by 1/64 mm. Repeat for the slot and the fixed point.
        eps = 1/64
        for d in (1, 2, 3):
            sites = {(x/2, y/2) for x in range(17) for y in range(17-x)}
            for e in (-eps, 0, eps):
                sites.update([(2+e, 0), (6+e, 0), (3+e, 3), (0, 2+e)])
            sites = [(x, y) for x, y in sites if (d >= 2 or not x) and (d >= 3 or not y)]
            for sign in (-1, 1):
                row = [sign*i for i in (3, 1, 2)[:d]]
                data = {"bars": 3, "plates": [[1], row]}
                layout = geometry(data)
                plate = layout["selectors"][1]
                self.assertEqual(list(plate["translation_hull"]), [(0, 0), (8, 0), (0, 8)][:d])
                self.assertEqual(len(plate["tips"]), d)
                for k, lit in enumerate(row):
                    pad, = [p for p in layout["pads"] if (p["plate"], p["bar"]) == (2, abs(lit))]
                    for x, y in sites:
                        tip = tip_solid(plate["tips"][k], [(x, y)])
                        weight = (1-(x+y)/8, x/8, y/8)[k]
                        for h in (0, 11.5, 12, 12.5, 14-eps, 14, 14+eps, 24):
                            q = h if lit > 0 else 24-h
                            actual = overlap(tip, pad_solid(pad, (q,)))
                            margin = min(weight-0.25, 14-h)
                            self.assertEqual(actual, (margin > 0)-(margin < 0),
                                             (d, lit, x, y, q))

    def test_attachment_faces(self):
        # Check the joints at rest. Each tip must sit fully on the spine
        # and each pad must meet the matching slab, with positive area.
        layout = geometry(EXAMPLE)
        for plate in layout["selectors"]:
            spine = sweep(rectangle(plate["spine_x"], plate["spine_y"]), plate["spine_z"])
            for tip in plate["tips"]:
                end = tip_solid(tip, [(0, 0)])
                self.assertEqual(overlap(spine, end), 0)
                for x, y in end[0]:
                    self.assertTrue(min(plate["spine_x"]) <= x <= max(plate["spine_x"]))
                    self.assertTrue(min(plate["spine_y"]) <= y <= max(plate["spine_y"]))
        for pad in layout["pads"]:
            low, high = pad["z_at_low"]
            upper, lower = layout["carrier_z_at_low"]
            self.assertTrue(high == upper[0] or low == lower[1])
            for _, y in pad["xy"]:
                v = y - (pad["bar"]-1)*layout["bar_pitch"]
                self.assertTrue(min(layout["carrier_local_y"]) <= v <= max(layout["carrier_local_y"]))

    def test_independent_tip_registration_limit(self):
        # A false triple can fit at three simultaneous tangencies once
        # individual tip positions may shift by half a mm per axis.
        layout = geometry({"bars": 3, "plates": [[1, 2, 3]]})
        plate, = layout["selectors"]
        for error, expected in ((0.5-1/64, 1), (0.5, 0)):
            shifts = [(error, error), (-error, 0), (0, -error)]
            for i, (tip, (dx, dy)) in enumerate(zip(plate["tips"], shifts), 1):
                pad, = [p for p in layout["pads"] if p["bar"] == i]
                end = tip_solid(tip, [(2.5+dx, 2.5+dy)])
                self.assertEqual(overlap(end, pad_solid(pad, (0,))), expected)

        # Add pairwise exclusions, leaving three isolated one-high states.
        # With the three displaced tips they all reach the same all-low pose.
        data = {"bars": 3, "plates": [[1, 2, 3], [-1, -2], [-1, -3], [-2, -3]]}
        bank = geometry(data)
        allowed = {word for word in range(8) if all(corner_options(
            bank, [24*((word >> i) & 1) for i in range(3)]))}
        self.assertEqual(allowed, {1, 2, 4})
        main = bank["selectors"][0]
        for tip, (dx, dy) in zip(main["tips"], [(0.5, 0.5), (-0.5, 0), (0, -0.5)]):
            x, y = tip["center"]
            tip["center"] = [x+dx, y+dy]
        mid = (2.5, 2.5)
        for high, start in enumerate(main["translation_hull"], 1):
            seats = [(8, 0) if pair[0] == -high else (0, 0) for pair in data["plates"][1:]]
            fixed = [(p,) for p in seats]
            bars = [(24 if row == high else 0,) for row in (1, 2, 3)]
            for motion, strokes in (
                ([(start, mid)] + fixed, bars),
                ([(mid,)] + fixed, [q+(0,) for q in bars]),
                ([(mid,)] + [(p, (0, 0)) for p in seats], [(0,)]*3),
            ):
                parts = solids(data, bank, motion, strokes)
                self.assertEqual(list(contacts(parts, penetration_only=True)), [], high)

    def test_full_sweeps_have_only_intended_contacts(self):
        # Independent bodies may be anywhere in their ranges at once.
        # Convex hulls here cover continua, including the diagonal edge.
        data = {"bars": 4, "plates": [[1], [-2, 1], [-1, 2, -3], [4, -3, 2],
                                         [-4, 3, 1], [3, -2, 4], [-1]]}
        layout = geometry(data)
        plates = [s["translation_hull"] for s in layout["selectors"]]
        bars = [(0, 24)]*data["bars"]
        expected = {(j, abs(lit)) for j, row in enumerate(data["plates"], 1) for lit in row}
        hits = []
        for owner, a, other, b in contacts(solids(data, layout, plates, bars)):
            self.assertIsNotNone(a, (owner, other, b))
            self.assertEqual(a, b, (owner, other))
            hits.append(a)
        self.assertCountEqual(hits, expected)

    def test_report_bands(self):
        # Include both possible memories at either threshold. Every order
        # of simultaneous changes gives one of these bit combinations.
        layout = geometry(EXAMPLE)
        legal = {0, 3, 6, 7, 8, 9, 13, 14, 15}
        levels = (0, 10, 11.5, 12, 12.5, 14, 24)
        # A seat is obstructed if any single bar's pad obstructs it.
        # Precompute per-bar geometry, without a Boolean clause solver.
        options = {}
        for i in range(4):
            for q in levels:
                single = dict(layout, pads=[p for p in layout["pads"] if p["bar"] == i+1])
                options[i, q] = corner_options(single, [q]*4)
        simultaneous = False
        for heights in product(levels, repeat=4):
            seats = [set.intersection(*choices) for choices in
                     zip(*(options[i, q] for i, q in enumerate(heights)))]
            if not all(seats):
                continue
            bits = [(0,) if q < 11.5 else (1,) if q > 12.5 else (0, 1) for q in heights]
            simultaneous |= sum(len(b) == 2 for b in bits) >= 2
            for row in product(*bits):
                word = sum(b << i for i, b in enumerate(row))
                self.assertIn(word, legal, heights)
        self.assertTrue(simultaneous)

    def test_registered_graph_and_shortest_route(self):
        for omit, distance in enumerate((6, 4, 2, 2, 4)):
            data = dict(EXAMPLE, plates=[p for i, p in enumerate(EXAMPLE["plates"], 1)
                                         if i != omit])
            layout = geometry(data)
            options = {v: corner_options(layout, [24*((v >> i) & 1) for i in range(4)])
                       for v in range(16)}
            legal = {v for v in options if all(options[v])}
            if not omit:
                self.assertEqual(legal, {0, 3, 6, 7, 8, 9, 13, 14, 15})
            paths = {0: [[0]]}
            for _ in range(distance):
                self.assertNotIn(3, paths)
                nxt = {}
                for u, routes in paths.items():
                    for v in legal:
                        if (u ^ v).bit_count() == 1:
                            self.assertTrue(all(a & b for a, b in zip(options[u], options[v])))
                            nxt.setdefault(v, []).extend(route+[v] for route in routes)
                paths = nxt
            self.assertEqual(len(paths[3]), 1)
            if not omit:
                self.assertEqual(paths[3][0], EXAMPLE["route"])

    def test_swept_route(self):
        layout = geometry(EXAMPLE)
        plan = lift(EXAMPLE)
        positions = list(plan["initial_xy"])
        for pos, plate in zip(positions, layout["selectors"]):
            self.assertIn(pos, plate["translation_hull"])
        heights = [24*((plan["first"] >> i) & 1) for i in range(4)]
        words = [plan["first"]]
        for move in plan["moves"]:
            plates = [(p,) for p in positions]
            bars = [(q,) for q in heights]
            if "plate" in move:
                i = move["plate"]-1
                self.assertIn(move["xy"], layout["selectors"][i]["translation_hull"])
                plates[i] = (positions[i], move["xy"])
                positions[i] = move["xy"]
            else:
                i = move["bar"]-1
                self.assertEqual(abs(heights[i]-move["height"]), 24)
                bars[i] = (heights[i], move["height"])
                heights[i] = move["height"]
                words.append(sum((q//24) << j for j, q in enumerate(heights)))
            self.assertEqual(list(contacts(solids(EXAMPLE, layout, plates, bars))), [], move)
        self.assertEqual(words, EXAMPLE["route"])

    def test_invalid_inputs(self):
        for row in ([], [0], [-5], [True], [1, -1], [1, 2, 3, 4]):
            with self.assertRaises(ValueError):
                geometry(dict(EXAMPLE, plates=[row]))
        for route in ([], [1], [0, 0], [0, 1], [0, 3], [-1], [16]):
            with self.assertRaises(ValueError):
                lift(dict(EXAMPLE, route=route))


if __name__ == "__main__":
    unittest.main()
