"""Checks of the kinds of rule lists on small cases."""
import unittest

if __package__:
    from .rule_kinds import (IMP, NAND, OR, OR3, componentwise_bijunctive, faithful, nand_free,
                             not_all, or_free, rel, search, tight)
else:
    from rule_kinds import (IMP, NAND, OR, OR3, componentwise_bijunctive, faithful, nand_free,
                            not_all, or_free, rel, search, tight)

NAE = rel(3, [p for p in range(8) if p not in (0, 7)])


class RuleKinds(unittest.TestCase):
    def test_implication_from_or_and_nand(self):
        h, M = search([OR, NAND], IMP, hidden=1)
        self.assertEqual(faithful(M, 2, h), IMP[1])

    def test_not_all_equal_builds_the_clause(self):
        h, M = search([NAE, OR, NAND], OR3, hidden=2)
        self.assertEqual(h, 2)
        self.assertEqual(faithful(M, 3, h), OR3[1])
        self.assertFalse(tight([NAE, OR, NAND]))

    def test_ladder_kinds(self):
        for k in range(3, 6):
            r = not_all(k)
            self.assertTrue(or_free(r))
            self.assertFalse(nand_free(r))
            self.assertFalse(componentwise_bijunctive(r))


if __name__ == '__main__':
    unittest.main()
