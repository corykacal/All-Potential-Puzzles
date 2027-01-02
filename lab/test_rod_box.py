"""Check the plates and rods of lab/rod_box.py by listing every arrangement of their cells."""
import random
import unittest
from itertools import product

if __package__:
    from . import rod_box as rb
else:
    import rod_box as rb


def literals(n):
    return list(product(range(n), (False, True)))


def without(box, name, gone):
    """The same box after some cells of one part are cut away."""
    parts = dict(box.parts)
    parts[name] = frozenset(c for c in parts[name] if not gone(*c))
    return box._replace(parts=parts)


class ProofBox(unittest.TestCase):
    def test_words(self):
        rule = rb.read_rule("1 in or 2 out or 4 in")
        self.assertEqual(rule, ((0, False), (1, True), (3, False)))
        self.assertEqual(rb.read_rule(rb.write_rule(rule)), rule)
        for bad in ("", "1", "0 in", "1 in and 2 out", "one in"):
            with self.assertRaises(ValueError):
                rb.read_rule(bad)

    def test_every_rule_on_three_pieces(self):
        """Also the empty rule, doubled choices and rules that name a piece both ways."""
        for k in range(4):
            for rule in product(literals(3), repeat=k):
                box = rb.proof_box(3, [rule])
                self.assertEqual(rb.differences(box, 3, [rule]), [], rule)

    def test_lists_on_four_and_five_pieces(self):
        pick = random.Random(5)
        for n, m in ((4, 2), (4, 3), (4, 3), (5, 2), (5, 3)):
            rules = [tuple((i, pick.random() < .5) for i in pick.sample(range(n), 3))
                     for _ in range(m)]
            box = rb.proof_box(n, rules)
            self.assertEqual(rb.differences(box, n, rules), [], rules)
            self.assertTrue(rb.opens(rb.proof_pieces(box, n)))

    def test_outside(self):
        box = rb.proof_box(4, [rb.read_rule("1 in or 2 out or 4 in")] * 3)
        size = [b - a + 1 for a, b in zip(*box.size)]
        self.assertEqual(size, [8 * 3 + 4 + 3, 3 * 4 + 2 * 3 + 3, 4 + 7])
        self.assertEqual(len(box.parts), 7)

    def test_a_missing_arm_is_found(self):
        rule = rb.read_rule("1 in or 2 out or 3 in")
        box = rb.proof_box(3, [rule])
        for i, out in rule:
            layer = 3 * i + (1 if out else 2)
            broken = without(box, "rod 1", lambda x, y, z: y == layer and x != 2)
            wrong = rb.differences(broken, 3, [rule])
            self.assertTrue(any("illegal position" in line for line in wrong), wrong)

    def test_a_missing_stop_is_found(self):
        rule = rb.read_rule("1 in or 2 out or 3 in")
        box = rb.proof_box(3, [rule])
        broken = without(box, "plate 2", lambda x, y, z: (x, z) == (5, 0))
        self.assertTrue(rb.differences(broken, 3, [rule]))


if __name__ == "__main__":
    unittest.main()
