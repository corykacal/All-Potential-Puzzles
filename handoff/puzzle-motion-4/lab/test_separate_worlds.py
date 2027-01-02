import random
import unittest
from itertools import combinations, product

from separate_worlds import (HALVES, TEN, chessboards, cover_bound, cut_off, cut_off_poses, from_poses,
                             legal, most, pieces, ring, simple_bound,
                             three_bars)


def random_machine(R, places, share):
    n = len(places)
    return {(i, a, j, b) for i, j in combinations(range(n), 2)
            for a in range(places[i]) for b in range(places[j]) if R.random() < share}


class SeparateWorlds(unittest.TestCase):
    def test_two_places(self):
        R = random.Random(1)
        seen = set()
        for _ in range(1500):
            n = R.randint(1, 7)
            bad = random_machine(R, [2] * n, R.choice((.08, .15, .25)))
            S = legal([2] * n, bad)
            parts = pieces(S)
            self.assertLessEqual(len(parts), 2 ** (n // 2))
            if parts and min(map(len, parts)) > 1:
                self.assertLessEqual(len(parts), 2 ** ((n - 1) // 2))
            tied = [(i, j) for i, j in combinations(range(n), 2)
                    if len({(p[i] + p[j]) % 2 for p in S}) == 1 and len({p[i] for p in S}) == 2]
            where = {p: c for c, part in enumerate(parts) for p in part}
            for p, q in ((R.choice(S), R.choice(S)) for _ in range(6 if S else 0)):
                kind, way = ring([2] * n, bad, p, q)
                self.assertEqual(kind == 'play', where[p] == where[q])
                self.assertEqual(kind == 'ring', any(p[i] != q[i] for i, j in tied))
                if kind == 'ring':
                    seen.add(len(way))
                    self.assertTrue(2 <= len(way) == len(set(way)) <= n)
                    only = {c for i, j in zip(way, way[1:] + way[:1])
                            for c in [(i, q[i], j, p[j]) if i < j else (j, p[j], i, q[i])]}
                    self.assertLessEqual(only, bad)
                    parts2 = pieces(legal([2] * n, only))
                    self.assertFalse(any(p in c and q in c for c in parts2))
                else:
                    self.assertEqual(len(way) - 1, sum(a != b for a, b in zip(p, q)))
        self.assertTrue({2, 3} <= seen)

    def test_ring_needs_all_contacts(self):
        for n in range(2, 8):
            bad = {(i, 1, i + 1, 0) for i in range(n - 1)} | {(0, 0, n - 1, 1)}
            self.assertEqual(len(pieces(legal([2] * n, bad))), 2)
            for c in bad:
                self.assertEqual(len(pieces(legal([2] * n, bad - {c}))), 1)

    def test_chessboards(self):
        for n, k in [(1, 5), (2, 2), (2, 3), (2, 6), (3, 2), (3, 3), (3, 5), (4, 3), (4, 4), (5, 3), (6, 2)]:
            parts = pieces(legal(*chessboards(n, k)))
            self.assertEqual(len(parts), most(n, k))
            self.assertEqual({len(c) for c in parts}, {1})

    def test_bounds(self):
        for m in range(1, 60):
            k = 2 * m + 1
            self.assertEqual(cover_bound(2, m), most(2, k))
            self.assertEqual(cover_bound(4, m), most(4, k))
            around, bound, mu = three_bars(m)
            self.assertEqual(bound, most(3, k))
            self.assertEqual(around[::2], [1, 1])
            self.assertGreaterEqual(around[3], 1)
            self.assertLessEqual((1 - around[1]) * 2 * (m + 1), mu)
            for n in range(1, 9):
                self.assertGreaterEqual(simple_bound(n, k), most(n, k))
        R = random.Random(2)
        for _ in range(300):
            places = [R.randint(1, 4) for _ in range(R.randint(1, 4))]
            n = len(places)
            bound = 2 ** (n // 2)
            for x in places:
                bound *= (x + 1) // 2
            bad = random_machine(R, places, R.choice((.2, .4, .5)))
            self.assertLessEqual(len(pieces(legal(places, bad))), bound)

    def test_empty_lines(self):
        """The count b <= 2(m+1)E and the sharper bound it gives, on random machines of three bars."""
        R = random.Random(3)
        met = 0
        for _ in range(1500):
            m = R.choice((1, 2, 2, 3))
            k = 2 * m + 1
            bad = random_machine(R, [k] * 3, R.choice((.1, .2, .3, .5)))
            if R.random() < .5:
                bad |= {(i, a, j, b) for i, j in combinations(range(3), 2) for a in range(k)
                        for b in range(k) if (a + b) % 2 == (i + j == 1) and R.random() < .8}
            S = legal([k] * 3, bad)
            parts = pieces(S)
            b = sum({sum(x % 2 for x in p) for p in part} == {1} for part in parts)
            used = {(i, p[:i] + p[i + 1:]) for p in S for i in range(3)}
            E = sum((i, line) not in used for i in range(3) for line in product(range(0, k, 2), repeat=2))
            self.assertLessEqual(b, 2 * (m + 1) * E)
            around, bound, mu = three_bars(m)
            self.assertLessEqual(len(parts) - (1 - around[1]) * b, bound - mu * E)
            met += b > 0
        self.assertGreater(met, 100)

    def test_two_bars_completely(self):
        cells = list(product(range(3), repeat=2))
        best = pairs = 0
        for mask in range(512):
            parts = pieces([c for i, c in enumerate(cells) if mask >> i & 1])
            best = max(best, len(parts))
            if parts and min(map(len, parts)) > 1:
                pairs = max(pairs, len(parts))
        self.assertEqual((best, pairs), (5, 2))

    def test_everything_moves(self):
        for k in range(3, 7):
            S = [(0, y) for y in range(k)] + [(x, k - 1) for x in range(1, k)] + [(k - 1, 0)]
            parts = pieces(legal([k, k], from_poses([k, k], S)))
            self.assertEqual(sorted(map(len, parts)), [1, 2 * k - 1])

    def test_ten_poses_force_an_eleventh(self):
        bad = from_poses([3] * 3, TEN)
        self.assertEqual(bad, {(0, 1, 1, 0), (0, 2, 1, 2), (1, 1, 2, 0), (1, 2, 2, 2), (0, 0, 2, 1), (0, 2, 2, 2)})
        self.assertEqual(pieces(legal([3] * 3, bad)), [[(0, 0, 0)], TEN])

    def test_halves(self):
        A, B = HALVES
        bad = from_poses([3] * 4, A + B)
        self.assertEqual(sorted(pieces(legal([3] * 4, bad))), sorted([A, B]))
        for half in HALVES:
            self.assertEqual(len(half), 11)
            for i in range(4):
                self.assertEqual({p[i] for p in half}, {0, 1, 2})

    def test_share(self):
        for n, k in [(2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (3, 3), (4, 3), (2, 5), (3, 4)]:
            S = legal(*cut_off(n, k))
            self.assertEqual(len(S), cut_off_poses(n, k))
            self.assertIn([(0,) * n], pieces(S))
        for n, k in [(2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (3, 3), (4, 3), (3, 4)]:
            top = 0
            for f in product(range(n), repeat=n):
                if all(f[i] != i for i in range(n)):
                    top = max(top, sum(all(p[i] != 1 or p[f[i]] for i in range(n))
                                       for p in product(range(k), repeat=n)) if n < 5 or f[0] == 1 else 0)
            self.assertEqual(top, cut_off_poses(n, k))
        contacts = [(i, a, j, b) for i, j in combinations(range(3), 2) for a in (0, 1) for b in (0, 1)]
        most_hidden = 0
        for mask in range(4096):
            S = legal([2] * 3, {c for i, c in enumerate(contacts) if mask >> i & 1})
            for part in pieces(S):
                most_hidden = max(most_hidden, 1 - len(part) / len(S))
        self.assertAlmostEqual(most_hidden, 2 / 3)


if __name__ == '__main__':
    unittest.main()
