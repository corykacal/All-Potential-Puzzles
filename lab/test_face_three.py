"""Reproduce the 377-position twins in research/spaces/face_three.md. No output files."""
from collections import Counter
from itertools import combinations
import unittest

if __package__:
    from . import face_atlas as atlas
    from .test_face_atlas import betti, decode, ref_routes, slice_cells
else:
    import face_atlas as atlas
    from test_face_atlas import betti, decode, ref_routes, slice_cells


MISSIONS = dict(anchors=[[1, 2, 3]], size=4, missions=[
    [1, 2, [[1]]],
    [1, 3, [[1], [2]]],
    [2, 3, [[1, 2], [2, 3], [1, 3]]],
])
# Facets of Q in local station-3 labels. The triangle has no filled interior.
PATH = ((1, 2), (2, 3), (3, 4))
TRIANGLE = ((1, 2), (2, 3), (1, 3), (4,))
EMPTY = frozenset()


def build(q):
    """Return the stations and legal faces. A single point gives the common base."""
    groups, generators = atlas.build(MISSIONS)
    a, b, c = groups[1], groups[2], groups[3]
    u, v = a[-1], b[-1]
    # Thicken both spare rows over station 3 and cone to the other root.
    for spare in (u, v):
        generators.add(frozenset((a[0], b[0], spare, *c)))
    # Join the spare edge to Q, which must contain the old third root.
    assert any(1 in f for f in q)
    for f in q:
        generators.add(frozenset([u, v] + [c[i-1] for i in f]))
    return groups, atlas.faces(generators)


class ThreeStationTests(unittest.TestCase):
    def test_only_three_station_faces_change(self):
        groups, base = build(((1,),))
        self.assertEqual(len(base)-1, 371)
        self.assertEqual(betti(base - {EMPTY}), (1,))
        path, triangle = (build(q)[1] for q in (PATH, TRIANGLE))
        self.assertEqual(path - triangle, {frozenset((4, 8, 11, 12))})
        self.assertEqual(triangle - path, {frozenset((4, 8, 9, 11))})
        for legal, expected in ((path, (1,)), (triangle, (1, 0, 1, 1))):
            self.assertEqual(len(legal)-1, 377)
            self.assertEqual(Counter(map(len, legal - {EMPTY})),
                             dict(enumerate((12, 66, 127, 107, 48, 15, 2), 1)))
            self.assertEqual(betti(legal - {EMPTY}), expected)
            for k, (a, b) in enumerate(combinations(groups.values(), 2)):
                labels = set(a + b)
                self.assertEqual({s for s in legal if s <= labels},
                                 {s for s in base if s <= labels})
                cells = slice_cells(legal, a, b)
                self.assertEqual(betti(cells), ((1,), (2,), (1, 1))[k])
                self.assertEqual(ref_routes(legal, a, b), (8, (2304, 3972, 3984)[k]))

    def test_one_step_choice_and_slider_replay(self):
        for q, allowed, blocked in ((PATH, 12, 9), (TRIANGLE, 9, 12)):
            groups, legal = build(q)
            flips = [1, 2, 3, 8, 11, allowed]
            route = [list(groups[1])]
            for bar in flips:
                route.append(sorted(set(route[-1]) ^ {bar}))
            self.assertTrue(all(frozenset(s) in legal for s in route))
            self.assertNotIn(frozenset(route[-2] + [blocked]), legal)
            model = dict(vertices=12, route=route,
                         forbidden=atlas.ordered(atlas.restrictions(legal)))
            self.assertEqual(decode(model), legal)
            bank = atlas.face_lift.compile_bank(model)
            moves = atlas.face_lift.triangle.lift(bank)["moves"]
            self.assertEqual([m["bar"] for m in moves if m.get("bar", 13) <= 12],
                             flips)


if __name__ == "__main__":
    unittest.main()
