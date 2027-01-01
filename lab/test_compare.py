"""Run from the repository root with python -B -m unittest lab.test_compare."""

import unittest
from itertools import product

if __package__:
    from .compare import compare, example, track_stack
else:
    from compare import compare, example, track_stack


def machine(edges, start="s", goal="g"):
    return {"start": [start], "goal": [goal], "edges": edges}


class ComparisonTests(unittest.TestCase):
    def test_four_extension_effects(self):
        route = ["s", "hold", "g"]
        for price, effect in [(1, "raises_minimum"), (2, "removes_some_fastest"),
                              (3, "changes_only_slower"), (None, "invisible")]:
            with self.subTest(price=price):
                left = [route, ["s", "tap", "g"]] if price else [route]
                result = compare({"left": machine(left), "right": machine([route]),
                                  "costs": {"hold": 2, "tap": price or 1}})
                self.assertEqual(result["right_extension"], effect)
                self.assertEqual(result["equal"], price is None)
                self.assertIsNone(result["right_only"])

    def test_budget_and_hidden_choices(self):
        spec = example("soundings")
        self.assertEqual(compare(spec)["right_only"]["record"], ["pass"])
        for budget in ([3, 9], [11, 1], [6, 6]):
            self.assertTrue(compare({**spec, "budget": budget})["equal"])
        # The two legs must spend from the same account. Neither route has (1,1).
        route = machine([["s", None, "x", [1, 2]], ["s", None, "x", [2, 1]],
                         ["x", "pass", "g", [1, 1]]])
        result = compare({"left": route, "right": machine([]), "budget": [2, 2]})
        self.assertTrue(result["equal"])
        self.assertIsNone(result["right_extension"])

    def test_silent_closure_and_reopening_a_goal(self):
        spec = {"left": machine([["s", None, "s"], ["s", None, "g", [1]],
                                 ["g", "again", "x"], ["x", None, "g", [1]]]),
                "right": machine([], start="g"), "budget": [2]}
        answer = compare(spec)
        self.assertEqual(answer["both"], {"record": [], "cost": 0})
        self.assertEqual(answer["left_only"]["record"], ["again"])
        self.assertTrue(compare({**spec, "budget": [1]})["equal"])

    def test_two_soundings_with_aggregate_limits(self):
        spec = example("soundings")
        for side in ("left", "right"):
            routes = spec[side]["edges"]
            routes.extend([["b", "pass", "c", edge[3]] for edge in routes])
            spec[side]["goal"] = ["c"]
        # Two passes spend at most 22 per coordinate, so larger bounds add nothing.
        for a, b in product(range(23), repeat=2):
            answer = compare({**spec, "budget": [a, b]})
            self.assertTrue(answer["equal"], (a, b))

    def test_nondeterminism_and_feedback(self):
        spec = example("click")
        self.assertTrue(compare(spec)["equal"])
        answer = compare({**spec, "observe": True})
        self.assertEqual(answer["left_only"]["record"], [["push", "click"]])
        self.assertEqual(answer["right_only"]["record"], [["push", "quiet"]])
        spec["left"]["edges"].append(["s", "push", "g", [], "quiet"])
        self.assertIsNone(compare({**spec, "observe": True})["right_only"])

    def test_dijkstra_relaxation_and_zero_cycles(self):
        graph = machine([["s", "fast", "g"], ["s", "free", "x"], ["x", "free", "s"],
                         ["x", "finish", "g"]])
        result = compare({"left": graph, "right": machine([]),
                          "costs": {"fast": 9, "free": 0}})
        self.assertEqual(result["left_only"], {"cost": 1, "record": ["free", "finish"]})

    def test_track_costs_and_subdivision(self):
        for width, costs in [(1, (30, 36)), (2, (60, 70)), (10, (300, 342))]:
            result = compare(example("tracks", width))
            self.assertEqual((result["both"]["cost"], result["left_only"]["cost"]), costs)
            self.assertIsNone(result["right_only"])
            self.assertEqual(result["right_extension"], "changes_only_slower")
        # Double every edge explicitly. The probe then consists of two unit steps.
        expanded = []
        for turns in [(3, 2, 5, 1), (4, 1, 3, 2), (3, 2)]:
            path = [0]
            for target in (*turns, 6):
                while path[-1] != 2 * target:
                    path.append(path[-1] + (1 if path[-1] < 2 * target else -1))
            expanded.append(path)
        physical = compare({"left": track_stack(expanded[:2], False),
                            "right": track_stack(expanded, False)})
        self.assertEqual(physical["left_only"]["cost"], 70)
        self.assertEqual(physical["both"]["cost"], 60)
        witness = compare(example("tracks", 2))["left_only"]["record"]
        self.assertEqual(witness.count("probe_U"), 1)
        units = "".join({"U": "UU", "D": "DD", "probe_U": "UD"}[x] for x in witness)
        # Replay each path separately, without a joint graph or the Machine class.
        accepted = []
        for path in expanded:
            states = {0}
            for letter in units:
                states = {j for i in states for j in (i - 1, i + 1)
                          if 0 <= j < len(path) and path[j] - path[i] == (1 if letter == "U" else -1)}
            accepted.append(len(path) - 1 in states)
        self.assertEqual(accepted, [True, True, False])

    def test_all_two_state_unary_machines(self):
        # Each pair of subsets repeats within 16 steps. Direct enumeration is exact.
        cases = []
        for mask, goals in product(range(16), range(4)):
            edges = [[str(i), "a", str(j)] for i, j in product(range(2), repeat=2)
                     if mask & (1 << (2 * i + j))]
            spec = {"start": ["0"], "goal": [str(i) for i in range(2) if goals >> i & 1],
                    "edges": edges}
            states = 1
            success = []
            for _ in range(16):
                success.append(bool(goals & states))
                states = ((mask & 3) if states & 1 else 0) | ((mask >> 2) if states & 2 else 0)
            cases.append((spec, success))
        for (left, a), (right, b) in product(cases, repeat=2):
            result = compare({"left": left, "right": right})
            for key, flags in [("both", (True, True)), ("left_only", (True, False)),
                               ("right_only", (False, True))]:
                n = next((i for i, v in enumerate(zip(a, b)) if v == flags), None)
                expected = None if n is None else {"cost": n, "record": ["a"] * n}
                self.assertEqual(result[key], expected)

    def test_invalid_inputs(self):
        spec = example("click")
        for bad in [{"costs": {"push": -1}}, {"budget": [True]}, {"observe": 1},
                    {"left": machine([["s", None, "g", [], "heard"]])},
                    {"right": machine([["s", "a", "g", [1]]])}, {"cost": {}}]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                compare({**spec, **bad})


if __name__ == "__main__":
    unittest.main()
