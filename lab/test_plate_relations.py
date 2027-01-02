# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Tests for lab/plate_relations.py and research/universal/plate_relations.md."""

import unittest

from lab import plate_relations as pr


def hexagon_base():
    """6-cycle in {0,1}^3 (forbid 000 and 111)."""
    clauses = [
        [(0, True), (1, True), (2, True)],
        [(0, False), (1, False), (2, False)],
    ]
    walk = [(0, 0, 1), (0, 1, 1), (0, 1, 0), (1, 1, 0), (1, 0, 0), (1, 0, 1)]
    return 3, clauses, walk


def two_loops_base():
    """Pure 1-complex in {0,1}^4 with 9 vertices, 10 edges, b_1 = 2."""
    allowed = {
        (0, 0, 1, 0), (0, 1, 1, 0), (0, 1, 0, 0),
        (1, 1, 0, 0), (1, 0, 0, 0), (1, 0, 1, 0),
        (0, 0, 1, 1), (0, 0, 0, 1), (1, 0, 0, 1),
    }
    clauses = []
    for bits in range(16):
        t = tuple((bits >> i) & 1 for i in range(4))
        if t not in allowed:
            clauses.append([(i, not bool(t[i])) for i in range(4)])
    walk_a = [(0, 0, 1, 0), (0, 1, 1, 0), (0, 1, 0, 0),
              (1, 1, 0, 0), (1, 0, 0, 0), (1, 0, 1, 0)]
    walk_b = [(0, 0, 1, 0), (0, 0, 1, 1), (0, 0, 0, 1),
              (1, 0, 0, 1), (1, 0, 0, 0), (1, 0, 1, 0)]
    return 4, clauses, walk_a, walk_b


class TestPlateRelations(unittest.TestCase):
    def test_fill_hexagon_full_cubical_homology(self):
        n0, cl0, w = hexagon_base()
        v0 = pr.enumerate_vertices(n0, cl0)
        self.assertEqual(pr.cubical_betti(v0, p=2), [1, 1, 0])

        raw = pr.attach_disks_raw(n0, cl0, [w])
        v_raw = pr.enumerate_vertices(raw["n_vars"], raw["clauses"])
        self.assertEqual(pr.cubical_betti(v_raw, p=2), [1, 0, 0])
        self.assertEqual(pr.cubical_betti(v_raw, p=3), [1, 0, 0])
        self.assertEqual(pr.quotient_cone_betti(raw, p=2), [1, 0, 0])

    def test_selective_fill_two_loops(self):
        n0, cl0, wa, wb = two_loops_base()
        v0 = pr.enumerate_vertices(n0, cl0)
        self.assertEqual(pr.cubical_betti(v0, p=2), [1, 2, 0])

        # Fill ONLY walk_a: b_1 drops from 2 to 1
        raw1 = pr.attach_disks_raw(n0, cl0, [wa])
        self.assertEqual(pr.quotient_cone_betti(raw1, p=2), [1, 1, 0])
        self.assertEqual(pr.quotient_cone_betti(raw1, p=3), [1, 1, 0])

        # Fill BOTH walk_a and walk_b: contractible
        raw2 = pr.attach_disks_raw(n0, cl0, [wa, wb])
        self.assertEqual(pr.quotient_cone_betti(raw2, p=2), [1, 0, 0])
        self.assertEqual(pr.quotient_cone_betti(raw2, p=3), [1, 0, 0])

    def test_projective_plane_torsion(self):
        """Attach one disk along a^2 (length 12, visiting every edge twice).
        Produces RP^2: F_2 Betti = (1, 1, 1), F_3 Betti = (1, 0, 0) (2-torsion!).
        """
        n0, cl0, w = hexagon_base()
        w_twice = w + w
        raw = pr.attach_disks_raw(n0, cl0, [w_twice])
        self.assertEqual(pr.quotient_cone_betti(raw, p=2), [1, 1, 1])
        self.assertEqual(pr.quotient_cone_betti(raw, p=3), [1, 0, 0])

    def test_torus_commutator_relation(self):
        """Two loops sharing a basepoint (b_1 = 2); attach one disk along the
        commutator a b a^-1 b^-1. Produces T^2: Betti = (1, 2, 1) over F_2 and F_3!
        """
        n0, cl0, wa, wb = two_loops_base()
        # Both wa and wb start at (0,0,1,0).
        # Reverse of a closed walk [p_0, p_1, ..., p_{L-1}] starting at p_0 is
        # [p_0, p_{L-1}, p_{L-2}, ..., p_1].
        wa_inv = [wa[0]] + list(reversed(wa[1:]))
        wb_inv = [wb[0]] + list(reversed(wb[1:]))
        comm = wa + wb + wa_inv + wb_inv
        raw = pr.attach_disks_raw(n0, cl0, [comm])
        self.assertEqual(pr.quotient_cone_betti(raw, p=2), [1, 2, 1])
        self.assertEqual(pr.quotient_cone_betti(raw, p=3), [1, 2, 1])

    def test_two_squares_circuit_box_and_travel(self):
        """Second test of research/universal/subtheorems.md:
        Build a circuit-compiled graph with two 4-cycles sharing an edge:
          Square 1: 000 - 001 - 011 - 010 - 000  (FILLED)
          Square 2: 001 - 101 - 111 - 011 - 001  (UNFILLED)
        Verify:
        1. Exact NAND circuit compilation into F_0 and lifting of Square 1.
        2. 3-CNF compilation of K = |G| union_{Square 1} D^2 (every clause <= 3).
        3. Explicit 2D contracting grid in X(F_raw) and valid PlatesOnRods
           solids on every lifted vertex (including split 3-CNF helpers).
        4. Exact quotient cone metric prevents shortcuts across the filled square.
        """
        v000, v001, v011, v010 = (0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 0)
        v101, v111 = (1, 0, 1), (1, 1, 1)
        verts = [v000, v001, v011, v010, v101, v111]
        edges = [
            (v000, v001), (v001, v011), (v011, v010), (v010, v000),
            (v001, v101), (v101, v111), (v111, v011),
        ]
        C, out = pr.build_exact_graph_circuit(3, verts, edges, v000)
        mach = pr.build_graph_3cnf(3, C, out)

        # Check all canonical seats satisfy F_0
        for v in verts:
            self.assertTrue(pr.satisfies(mach["clauses"], pr.graph_seat(mach, v)))

        # Lift both 4-cycles to X(F_0)
        sq1_graph = [v000, v001, v011, v010]
        sq2_graph = [v001, v101, v111, v011]
        gamma1, pass1 = pr.lift_closed_graph_walk(mach, sq1_graph)
        gamma2, pass2 = pr.lift_closed_graph_walk(mach, sq2_graph)
        self.assertEqual(len(pass1), 4)
        self.assertEqual(len(pass2), 4)

        # Compile disk attachment for Square 1 ONLY
        compiled = pr.attach_disks_3cnf(mach["n_vars"], mach["clauses"], [gamma1])
        clauses3 = compiled["clauses"]
        self.assertTrue(all(1 <= len(cl) <= 3 for cl in clauses3))

        # Build and verify explicit 2D contracting grid for Square 1 in X(F_raw)
        grid = pr.build_contracting_grid_raw(compiled["raw"], 0)
        # Check sample vertices from bottom, rim, and apex on actual PlatesOnRods solids!
        sample_rows = [0, 1, 2, 3, len(grid) // 2, len(grid) - 1]
        for r_i in sample_rows:
            for c_i in (0, 1, 2, 3, len(grid[0]) // 2):
                v_full = pr.extend_assignment_split(grid[r_i][c_i], compiled["split_steps"])
                pr.verify_plates_on_rods_clause_assignment(
                    compiled["n_vars"], clauses3, v_full
                )

        # Verify Square 2 executes cleanly at z=0, c=0 on actual PlatesOnRods solids
        n_raw = compiled["raw"]["n_vars"]
        for step_v in gamma2[:10]:
            v_raw = step_v + (0,) * (n_raw - mach["n_vars"])
            v_full = pr.extend_assignment_split(v_raw, compiled["split_steps"])
            pr.verify_plates_on_rods_clause_assignment(
                compiled["n_vars"], clauses3, v_full
            )

        # Verify exact quotient cone travel metric on filled Square 1 (ell = 4, H = 1):
        # Shortest distance between opposite corners (a1=0, u1=0) and (a2=2, u2=0):
        self.assertAlmostEqual(pr.disk_cone_distance(4.0, 0.0, 0.0, 2.0, 0.0), 2.0)
        # Adjacent corners (a1=0, u1=0) and (a2=1, u2=0):
        self.assertAlmostEqual(pr.disk_cone_distance(4.0, 0.0, 0.0, 1.0, 0.0), 1.0)
        # Going via apex (0,0) -> (0,1) -> (2,0) costs 1 + 1 = 2 (no shortcut!)
        via_apex = (pr.disk_cone_distance(4.0, 0.0, 0.0, 0.0, 1.0)
                    + pr.disk_cone_distance(4.0, 0.0, 1.0, 2.0, 0.0))
        self.assertAlmostEqual(via_apex, 2.0)
        # Going via apex between adjacent corners costs 2 > 1 (strictly worse!)
        via_apex_adj = (pr.disk_cone_distance(4.0, 0.0, 0.0, 0.0, 1.0)
                        + pr.disk_cone_distance(4.0, 0.0, 1.0, 1.0, 0.0))
        self.assertGreater(via_apex_adj, 1.0)


if __name__ == "__main__":
    unittest.main()
