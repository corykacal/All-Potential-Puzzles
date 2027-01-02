"""Tests for shape_from_circuit.py. They flood the reachable poses and recompute Betti numbers over
GF(2) of the cube complex from scratch, independently of the proof. About 15 seconds."""
import unittest
import shape_from_circuit as S


def move_graph_edges(R, n):
    out = set()
    for v in R:
        for k in range(n):
            w = v[:k] + (1 - v[k],) + v[k + 1:]
            if w in R:
                out.add(frozenset((v, w)))
    return out


def order_complex_betti(m, k):
    """Order complex of Q(m,k): (i,j) < (i',j') when i < i' and j <= j'."""
    pts = [(i, j) for i in range(m) for j in range(k)]
    less = lambda p, q: p[0] < q[0] and p[1] <= q[1]
    chains = [(p,) for p in pts]
    level = list(chains)
    while level:
        level = [c + (q,) for c in level for q in pts if less(c[-1], q)]
        chains += level
    facets = lambda c: [c[:t] + c[t + 1:] for t in range(len(c))] if len(c) > 1 else []
    return S.betti(chains, facets, lambda c: len(c) - 1)


class Chains(unittest.TestCase):
    def test_grid_poset_contractible_exactly_when_enough_copies(self):
        for k in range(1, 4):
            for m in range(1, 5):
                b = order_complex_betti(m, k)
                self.assertEqual(b == [1], m >= k, (m, k, b))


class Checker(unittest.TestCase):
    def test_code_graph_blank_tree_and_one_bit_edges(self):
        for name, (R, n) in S.RULES.items():
            ch = S.Checker(lambda v: v in R, n)
            self.assertTrue(ch.base_is_tree(), name)
            self.assertTrue(S.edges_flip_one_bit(ch), name)
            self.assertEqual(len(ch.code(0)), 5 * n + 2, name)

    def test_small_gadget_of_first_version(self):
        R, n = S.RULES["path of three (n=2)"]
        ch = S.PathChecker(lambda v: v in R, n)
        self.assertTrue(ch.is_forest())
        self.assertTrue(S.embedding_exact(ch))

    def test_base_tree_accepts_exactly_the_legal_faces(self):
        for name, (R, n) in S.RULES.items():
            ch = S.Checker(lambda v: v in R, n)
            base = ch.component(ch.blank)
            acc = {ch.accept_face(i) for i in base} - {None}
            self.assertEqual(acc, set(S.legal_faces(R, n)), name)
            # no two accepting configurations are adjacent
            for (u, w) in ch.E:
                self.assertFalse(ch.accept_face(u) and ch.accept_face(w), name)

    def test_garbage_accepts_illegal_faces(self):
        R, n = S.RULES["path of three (n=2)"]
        ch = S.Checker(lambda v: v in R, n)
        every = {ch.accept_face(i) for i in range(len(ch.V))} - {None}
        self.assertIn((S.FREE, S.FREE), every)  # unreachable ACC for the illegal square
        base = ch.component(ch.blank)
        self.assertFalse(any(ch.accept_face(i) == (S.FREE, S.FREE) for i in base))


class Shape(unittest.TestCase):
    def check(self, key, m, r=None, gadget=None):
        R, n = S.RULES[key]
        r = r or min(R)
        res = S.run(R, n, m, r, gadget=gadget)
        self.assertTrue(res["readings_ok"], key)
        self.assertEqual(res["betti"], res["target"], key)
        return res

    def test_path(self):
        self.check("path of three (n=2)", 2)

    def test_two_points_each_component(self):
        self.check("two points (n=2)", 2, (0, 0))
        self.check("two points (n=2)", 2, (1, 1))

    def test_hexagon_keeps_its_hole(self):
        res = self.check("hexagon with a hole (n=3)", 2)
        self.assertEqual(res["betti"], [1, 1])

    def test_full_square_three_copies(self):
        # the code graph gadget gives the same answer in about a minute (shape_from_circuit.py)
        self.check("full square (n=2)", 3, gadget=S.PathChecker)

    def test_fibres_connected_and_moves_lift(self):
        for key in ("path of three (n=2)", "hexagon with a hole (n=3)"):
            R, n = S.RULES[key]
            self.assertTrue(S.fibres_connected(R, n, 2, min(R)), key)
            ch = S.Checker(lambda v: v in R, n)
            M = S.Machine(ch, 2, n)
            verts = M.flood(S.start_pose(ch, 2, min(R)))
            lifted = {frozenset((s[0], t[0])) for s in verts for t in M.neighbours(s)
                      if t in verts and t[0] != s[0]}
            self.assertEqual(lifted, move_graph_edges(R, n), key)
            self.assertEqual({s[0] for s in verts}, set(R), key)


class Inner(unittest.TestCase):
    def test_two_stored_copies_over_the_code_graph(self):
        for R in ({(0,)}, {(0,), (1,)}):
            res = S.inner_level(R, 1)
            self.assertEqual(res["betti"], res["target"])
            self.assertTrue(res["fibres"])


class Controls(unittest.TestCase):
    def test_two_copies_fail_for_the_square(self):
        R, n = S.RULES["full square (n=2)"]
        res = S.run(R, n, 2, (0, 0), gadget=S.PathChecker)
        self.assertNotEqual(res["betti"], res["target"])

    def test_guess_instead_of_checker_fails(self):
        R, n = S.RULES["path of three (n=2)"]
        res = S.run(R, n, 2, (0, 0), mode="guess")
        self.assertFalse(res["readings_ok"])
        self.assertNotEqual(res["betti"], res["target"])

    def test_unreachable_poses_fail(self):
        R, n = S.RULES["path of three (n=2)"]
        res = S.run(R, n, 2, (0, 0), everything=True)
        self.assertFalse(res["readings_ok"])
        self.assertNotEqual(res["betti"], res["target"])


if __name__ == "__main__":
    unittest.main()
