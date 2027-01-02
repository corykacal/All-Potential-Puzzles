"""Checks for the second reading of the note on manifolds from straight bars.  No other program is used."""
import random
import sys
import unittest
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import manifold_bars_review as r


def studs_to_rules(studs):
    return [(i, j, lambda a, b, bad=frozenset(bad): (a, b) not in bad) for (i, j), bad in studs.items()]


class Surfaces(unittest.TestCase):
    def test_five_bars(self):
        for g in range(2, 9):
            tracks, rules = r.five_bars(g)
            self.assertEqual([n for _, n in tracks], [3, 3, 2 * g - 1, 3, 3])
            forbidden = sum(not f(a, b) for i, j, f in rules
                            for a in range(tracks[i][1]) for b in range(tracks[j][1]))
            self.assertEqual(forbidden, 3 * g - 1)
            P = r.legal_poses(tracks, rules)
            self.assertEqual(r.surface_report(tracks, P), (2 - 2 * g, True))
            if g < 4:
                self.assertEqual(r.betti2(tracks, P), [1, 2 * g, 1, 0, 0, 0])

    def test_two_wheels_one_bar(self):
        for g in range(2, 9):
            tracks, rules = r.two_wheels_one_bar(g)
            P = r.legal_poses(tracks, rules)
            self.assertEqual(len(P), 38 * (g - 1))
            self.assertEqual(r.surface_report(tracks, P), (2 - 2 * g, True))
        self.assertEqual(r.betti2(*(lambda t, q: (t, r.legal_poses(t, q)))(*r.two_wheels_one_bar(3))), [1, 6, 1, 0])

    def test_one_wheel_three_bars(self):
        for g in range(2, 9):
            tracks, rules = r.one_wheel_three_bars(g)
            self.assertEqual(r.surface_report(tracks, r.legal_poses(tracks, rules)), (2 - 2 * g, True))


class OneSided(unittest.TestCase):
    def test_band_and_closed_surface(self):
        tracks, rules = r.moebius_band()
        P = r.legal_poses(tracks, rules)
        self.assertEqual((len(P), r.band_report(tracks, P)), (31, (0, 28, False)))
        tracks, rules, boxes = r.one_sided_surface()
        P = r.legal_poses(tracks, rules)
        self.assertEqual((len(P), r.band_report(tracks, P)), (25, (0, 24, False)))
        # every box meets the band in rim edges only, each rim edge lies in one box, and there are six corners
        rim = {}
        for p in P:
            for i in range(4):
                q = r.step(tracks, p, i, 1)
                if q in P:
                    sides = sum({r.step(tracks, p, j, d), r.step(tracks, q, j, d)} <= P
                                for j in range(4) if j != i for d in (1, -1))
                    rim[p, q] = sides == 1
        inside = [{p for p in P if all(x in ok for x, ok in zip(p, box))} for box in boxes]
        for e, is_rim in rim.items():
            self.assertEqual(sum(set(e) <= M for M in inside), int(is_rim))
        for M in inside:
            self.assertEqual(M, {p for e in rim if set(e) <= M for p in e})
        corners = sum(sum(p in M for M in inside) == 2 for p in P)
        self.assertEqual(corners, 6)
        tracks, rules = r.mirrored(tracks, rules, boxes)
        Q = r.legal_poses(tracks, rules)
        self.assertEqual((len(Q), r.surface_report(tracks, Q)), (664, (-4 * corners, False)))

    def test_two_dials_and_a_slide(self):
        tracks, rules = r.two_wheels_one_bar(2)
        C, B, E = 0, 1, 2
        around = [(C, 1)] * 4 + [(B, 1)] * 4 + [(C, -1)] * 4 + [(B, -1)] * 4
        across = [(C, 1)] * 4 + [(E, 1)] * 2 + [(C, -1)] * 4 + [(E, -1)] * 2
        rest = [[q for q in rules if q is not x] for x in rules]
        self.assertEqual([r.left_over(tracks, q, (2, 2, 0), around) > 0 for q in [rules] + rest],
                         [True, False, True, True])
        self.assertEqual([r.left_over(tracks, q, (1, 1, 0), across) > 0 for q in [rules] + rest],
                         [True, True, False, True])


def holes(tracks, i, j, bad):
    """Ranges of the bounded pieces of the forbidden region of two straight bars (king steps between studs)."""
    m, n = tracks[i][1], tracks[j][1]
    left, out = set(bad), []
    while left:
        todo = [left.pop()]
        piece = list(todo)
        while todo:
            a, b = todo.pop()
            for q in [q for q in left if max(abs(q[0] - a), abs(q[1] - b)) == 1]:
                left.remove(q)
                todo.append(q)
                piece.append(q)
        A, B = [a for a, _ in piece], [b for _, b in piece]
        if 0 < min(A) and max(A) < m - 1 and 0 < min(B) and max(B) < n - 1:
            out.append((range(min(A) - 1, max(A) + 2), range(min(B) - 1, max(B) + 2)))
    return out


def splittings(x):
    if not x:
        yield []
    for k in range(1, len(x)):
        for rest in splittings(x[1:k] + x[k + 1:]):
            yield [(x[0], x[k])] + rest


def free_tori(tracks, studs):
    """Splittings of the straight bars into pairs with a hole for each pair, wheels free, no stud met."""
    bars = [i for i, (kind, _) in enumerate(tracks) if kind == 'bar']
    wheels = [i for i, (kind, _) in enumerate(tracks) if kind == 'wheel']
    count = 0
    for M in splittings(bars):
        for choice in product(*(holes(tracks, i, j, studs.get((i, j), ())) for i, j in M)):
            span = {w: range(tracks[w][1]) for w in wheels}
            for (i, j), (A, B) in zip(M, choice):
                span[i], span[j] = A, B
            count += all((i, j) in M or not any(a in span[i] and b in span[j] for a, b in bad)
                         for (i, j), bad in studs.items())
    return count


class Bound(unittest.TestCase):
    def test_wheels_count_twice(self):
        """No homology above s/2 + w for s bars and w wheels, and at s + 2w = 2d one torus for each free choice."""
        rnd = random.Random(2)
        seen = {}
        for trial in range(300):
            kinds = (('bar',) * 4, ('bar', 'bar', 'wheel'), ('bar', 'bar', 'wheel', 'wheel'), ('bar',) * 3 + ('wheel',),
                     ('bar', 'wheel', 'wheel'))[trial % 5]
            tracks = [(k, rnd.randint(3, 4 if len(kinds) == 4 else 6)) for k in kinds]
            studs, density = {}, rnd.choice((0, .01, .02, .05, .1))
            bars = [i for i, k in enumerate(kinds) if k == 'bar']
            rnd.shuffle(bars)
            pairs = {tuple(sorted(e)) for e in zip(bars[::2], bars[1::2])}
            for i, j in combinations(range(len(kinds)), 2):
                m, n = tracks[i][1], tracks[j][1]
                bad = {(a, b) for a in range(m) for b in range(n) if rnd.random() < density}
                if (i, j) in pairs and rnd.random() < .85:
                    bad = {(rnd.randint(1, m - 2), rnd.randint(1, n - 2)) for _ in range(rnd.randint(1, 3))}
                if bad:
                    studs[i, j] = bad
            P = r.legal_poses(tracks, studs_to_rules(studs))
            if not P:
                continue
            b = r.betti2(tracks, P) + [0]
            weight = sum(1 if k == 'bar' else 2 for k in kinds)
            self.assertFalse(any(b[weight // 2 + 1:]), (tracks, studs, b))
            if weight % 2 == 0:
                t = free_tori(tracks, studs)
                self.assertEqual(b[weight // 2], t, (tracks, studs, b))
                seen[kinds, t] = seen.get((kinds, t), 0) + 1
        for kinds in {k for k, _ in seen}:
            self.assertGreater(sum(c for (k, t), c in seen.items() if k == kinds and t), 8, kinds)

    def test_two_position_bar_can_be_dropped(self):
        """Forget a bar e with two positions and add the rule "x_i fits e = 0 or x_k fits e = 1".  Same homology.

        The new space is a union of old cells, so it is listed on the grid with half steps."""
        rnd = random.Random(8)
        rich = 0
        for trial in range(200):
            n = 3 if trial % 3 else 4
            tracks = [('bar', rnd.randint(3, 5 if n == 3 else 3)) for _ in range(n)]
            studs = {(i, j): {(a, b) for a in range(tracks[i][1]) for b in range(tracks[j][1]) if rnd.random() < .09}
                     for i, j in combinations(range(n), 2)}
            fit = [[{a for a in range(tracks[i][1]) if rnd.random() < .75} for i in range(n)] for _ in (0, 1)]
            full = tracks + [('bar', 2)]
            rules = studs_to_rules(studs) + [(i, n, lambda a, e, i=i: a in fit[e][i]) for i in range(n)]
            P = r.legal_poses(full, rules)
            if not P:
                continue
            # half steps: position 2a is the old position a, 2a+1 the step from a to a+1
            fine = [('bar', 2 * m - 1) for _, m in tracks]

            def ends(x):
                return {x // 2, (x + 1) // 2}

            def old(i, j):
                return lambda x, y: not any((a, b) in studs[i, j] for a in ends(x) for b in ends(y))

            def fits(e, i, x):
                return ends(x) <= fit[e][i]
            new = [(i, j, old(i, j)) for i, j in studs]
            new += [(i, k, lambda x, y, i=i, k=k: (fits(0, i, x) or fits(1, k, y)) and (fits(1, i, x) or fits(0, k, y))
                     and (fits(0, i, x) or fits(1, i, x)) and (fits(0, k, y) or fits(1, k, y)))
                    for i, k in combinations(range(n), 2)]
            Q = r.legal_poses(fine, new)
            a, b = r.betti2(full, P), r.betti2(fine, Q)
            self.assertEqual(a[:n + 1], b, (tracks, studs, fit))
            self.assertEqual(a[n + 1], 0)
            rich += a[1] > 0
        self.assertGreater(rich, 20)


class TwelveBars(unittest.TestCase):
    def test_dodecahedron(self):
        touch = r.dodecahedron_faces()
        self.assertTrue(all(len(x) == 5 for x in touch))
        # the clique complex: every link one circle of five, Euler number two, so a sphere
        edges = {frozenset((i, j)) for i in range(12) for j in touch[i]}
        faces = {frozenset(t) for t in combinations(range(12), 3) if all(b in touch[a] for a, b in combinations(t, 2))}
        four = [t for t in combinations(range(12), 4) if all(b in touch[a] for a, b in combinations(t, 2))]
        self.assertEqual((len(edges), len(faces), four), (30, 20, []))
        for i in range(12):
            ring = touch[i]
            self.assertTrue(all(len(touch[x] & ring) == 2 for x in ring))
            x = min(ring)
            seen = {x}
            todo = [x]
            while todo:
                new = (touch[todo.pop()] & ring) - seen
                seen |= new
                todo += new
            self.assertEqual(seen, ring)
        # poses: the bars halfway form a clique and the others are at one of two ends
        self.assertEqual(2 ** 12 + 12 * 2 ** 11 + 30 * 2 ** 10 + 20 * 2 ** 9, 69632)
        self.assertEqual(r.gap_sum(touch), 935)

    def test_plays(self):
        """Printed plays: with every bar flipped twice, shrinkable exactly when no unjoined pair takes turns."""
        names = 'T 1 2 3 4 5 6 7 8 9 10 B'.split()
        touch = {frozenset(x.split()) for x in
                 ['T %d' % k for k in range(1, 6)] + ['B %d' % k for k in range(6, 11)]
                 + ['%d %d' % (k, k % 5 + 1) for k in range(1, 6)] + ['%d %d' % (k + 5, k % 5 + 6) for k in range(1, 6)]
                 + ['%d %d' % (k + 5, k) for k in range(1, 6)] + ['%d %d' % (k + 5, k % 5 + 1) for k in range(1, 6)]}
        self.assertEqual(len(touch), 30)
        ring = {frozenset((str(k), str(k % 5 + 1))) for k in range(1, 6)}

        def turns(word, joined):
            w = word.split()
            return [(a, b) for a, b in combinations(sorted(set(w)), 2) if frozenset((a, b)) not in joined
                    and [x for x in w if x in (a, b)] in ([a, b, a, b], [b, a, b, a])]
        self.assertEqual(turns('1 5 2 1 3 2 4 3 5 4', ring), [])
        self.assertEqual(turns('1 5 2 3 1 2 4 3 5 4', ring), [('1', '3')])
        self.assertEqual(turns('10 9 5 10 4 9 5 3 8 4 2 T 3 1 2 T 6 1 7 B 6 8 7 B', touch), [])
        self.assertEqual(turns('10 9 5 10 4 9 5 3 8 4 2 T 1 3 2 T 6 1 7 B 6 8 7 B', touch), [('1', '3')])
        self.assertEqual(sorted(names), sorted(set('10 9 5 10 4 9 5 3 8 4 2 T 3 1 2 T 6 1 7 B 6 8 7 B'.split())))


if __name__ == '__main__':
    unittest.main()
