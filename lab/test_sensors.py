"""Run from the repository root with python -B -m unittest lab.test_sensors."""

import unittest
from itertools import combinations, product

if __package__:
    from .sensors import Lab, cards, counterweight, observer, reader, selector
else:
    from sensors import Lab, cards, counterweight, observer, reader, selector


def direct_rows():
    """Independent excursion counts on numbered rows. No DFA or twin graph."""
    # In each sheet the anchor tours use consecutive rows in opposite directions.
    # At capacity nine both tours are mandatory, with their order forced.
    worlds = []
    for split in (5, 3):
        edges = [[] for _ in range(10)]
        for first, last in ((0, split), (split, 10)):
            for u in range(first, last):
                v = u + 1 if u + 1 < last else first
                edges[u].append((v, 13 + u))
                edges[v].append((u, 13 + u))
        worlds.append(edges)

    def matching(edges, marked, anchor, tour):
        starts = [i for i in range(10) if ((i + 3) in marked) == (anchor in marked)]
        mass = {i: 1 for i in starts}
        for row in tour:
            moved = {}
            for u in mass:
                for v, number in edges[u]:
                    if (number in marked) == (row in marked):
                        moved[v] = moved.get(v, 0) + mass[u]
            mass = moved
        return sum(mass.get(i, 0) for i in starts)

    def valid(marked):
        for ref, split in enumerate((5, 3)):
            for k, world in enumerate(worlds):
                earn = matching(world, marked, 3, range(13, 13 + split))
                spend = matching(world, marked, 12, [*range(21, 12 + split, -1), 22])
                if earn * spend != int(k == ref):
                    return False
        return True

    return [marks for size in range(5) for marks in combinations(range(3, 23), size)
            if valid(set(marks))]


class SensorTests(unittest.TestCase):
    def replay(self, spec, marks, length):
        witness = Lab(spec).check(marks)
        self.assertIsNotNone(witness)
        self.assertEqual(len(witness["record"]), length)
        for start, key in zip(witness["start"], ("accept", "reject")):
            self.assertIn(start, spec["start"])
            state = start
            mission = spec["mission"]
            q = mission["start"]
            seen = []
            for i in witness[key]:
                src, coarse, event, dst, site = spec["edges"][i]
                self.assertEqual(src, state)
                state = dst
                q = mission["delta"][q][event]
                seen.append([coarse, int(site in marks)])
            self.assertIn(state, spec["terminal"])
            self.assertEqual(q in mission["accept"], key == "accept")
            self.assertEqual(seen, witness["record"])

    def test_selector_and_nonmonotone_marks(self):
        lab = Lab(selector())
        self.replay(selector(), [], 2)
        self.assertEqual(lab.minimum(True)["optima"], [["A", "C"], ["A", "D"],
                                                       ["B", "C"], ["B", "D"]])
        self.assertIsNone(lab.check(["A", "C"]))
        self.replay(selector(), ["A", "B", "C"], 2)

    def test_a_single_disjunction(self):
        # The only complete records are AB and CD. Either aligned difference suffices.
        spec = selector()
        spec["edges"] = [["in", "tap", "A", "p", "A"], ["p", "tap", "B", "out", "B"],
                         ["in", "tap", "C", "q", "C"], ["q", "tap", "D", "out", "D"]]
        spec["mission"] = observer(spec["edges"], False, lambda q, e: q or e == "A", bool)
        self.assertEqual(Lab(spec).minimum(True)["optima"], [["A"], ["B"], ["C"], ["D"]])
        for edge in spec["edges"]:
            edge[4] = None
        self.assertIsNone(Lab(spec).minimum()["minimum"])

    def test_seven_cards_and_three_way_matchgate(self):
        self.assertIsNone(Lab(cards()).minimum()["minimum"])
        answer = Lab(cards(True)).minimum(True)
        self.assertEqual(answer["minimum"], 3)
        self.assertIn(["0", "2", "4"], answer["optima"])
        edges = [["s", "out", x, "m", x] for x in "012"]
        edges += [["m", "back", x, "t", x] for x in "012"]
        mission = observer(edges, "", lambda q, e: q + e if len(q) < 2 else q,
                           lambda q: q in ("00", "11", "22"))
        spec = {"start": ["s"], "terminal": ["t"], "edges": edges, "mission": mission}
        self.assertIsNone(Lab(spec).minimum()["minimum"])

    def test_every_card_subgame_against_exhaustive_markings(self):
        spec = cards()
        # Check every subset of the seven cards, including the empty challenge.
        for active in product((False, True), repeat=7):
            chosen = [i for i, on in enumerate(active) if on]
            edges = [r for r in spec["edges"] if r[0] != "in" or active[int(r[1])]]
            lab = Lab({**spec, "edges": edges})
            expected = []
            for size in range(8):
                for marked in combinations(range(7), size):
                    if all(len({i in marked, (i + 1) % 7 in marked,
                                (i + 3) % 7 in marked}) > 1 for i in chosen):
                        expected.append(list(map(str, marked)))
                if expected:
                    break
            self.assertEqual(lab.minimum(True)["optima"], expected)

    def test_distinct_starts_shared_site_and_cycles(self):
        edges = [["s", "pulse", "x", "s", None], ["t", "pulse", "x", "t", None],
                 ["s", "end", "good", "u", "A"], ["t", "end", "bad", "v", "A"]]
        spec = {"start": ["s", "t"], "terminal": ["u", "v"], "edges": edges,
                "mission": observer(edges, False, lambda q, e: e == "good", bool)}
        self.replay(spec, ["A"], 1)
        self.assertIsNone(Lab(spec).minimum()["minimum"])
        edges[-1][-1] = None
        self.assertEqual(Lab(spec).minimum()["marked"], ["A"])
        edges[-1][1] = "different"
        self.assertEqual(Lab(spec).minimum()["minimum"], 0)

    def test_counterweight_readers(self):
        spec = counterweight()
        lab = Lab(spec)
        self.replay(spec, [], 16)
        self.replay(spec, reader(0, lab.sites), 16)
        self.replay(spec, reader(2, lab.sites), 64)
        for j in (1, 3):
            self.assertIsNone(lab.check(reader(j, lab.sites)))

    def test_counterweight_minima_and_independent_count(self):
        cases = {"rows": [["12", "13", "20", "3"]],
                 "undirected": [["A", "AB", "HI", "J"]],
                 "directed": [["A", "AB", "IH", "J"], ["A", "BC", "J", "JI"]]}
        for layout, expected in cases.items():
            with self.subTest(layout=layout):
                result = Lab(counterweight(layout)).minimum(True)
                self.assertEqual(result["minimum"], 4)
                self.assertEqual(result["optima"], expected)
        self.assertEqual(direct_rows(), [(3, 12, 13, 20)])

    def test_exchange_direction_matters(self):
        cases = {"rows": (5, 9), "undirected": (5, 6), "directed": (4, 2)}
        for layout, expected in cases.items():
            result = Lab(counterweight(layout, True)).minimum(True)
            self.assertEqual((result["minimum"], len(result["optima"])), expected)

    def test_invalid_inputs(self):
        spec = selector()
        with self.assertRaises(ValueError):
            Lab(spec).check(["absent"])
        spec["mission"]["delta"]["0"].pop("A")
        with self.assertRaises(ValueError):
            Lab(spec)
        spec = selector()
        spec["terminal"].append("middle")
        with self.assertRaises(ValueError):
            Lab(spec)


if __name__ == "__main__":
    unittest.main()
