"""Eleven Bells. Raw key-by-key solver and checks for research/puzzles/hand_resume.md."""

from collections import Counter
from itertools import combinations, permutations
import sys
import unittest


def bells(n=5, h=2):
    """Number positions by row, with the apex last."""
    if n < 5 or n % 2 == 0 or h < 2:
        raise ValueError("odd width >= 5 and at least two rows required")
    adj = [set() for _ in range(n*h+1)]

    def connect(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for i in range(n):
        connect(i, (i+1) % n)
        connect((h-1)*n+i, n*h)
        for j in range(1, h):
            for sign in (-1, 1):
                connect(j*n+i, (j-1)*n + (i+sign) % n)
    return tuple(tuple(sorted(row)) for row in adj)


def hardest(n=5, h=2):
    columns = [*range(0, n-1, 2), *range(1, n-1, 2), n-1]
    return tuple(j*n+i for i in columns for j in range(h)) + (n*h,)


def solve(adj, order, laps, early=False):
    """Minimum slides, number of optimal schedules and one witness.

    A witness gives the initial mute and the call numbers and destinations
    of each slide. In early mode any number of slides before a call is legal.
    """
    n = len(adj)
    if sorted(order) != list(range(n)) or laps < 1:
        raise ValueError("need a permutation and positive lap count")
    best = None

    def merge(old, candidate):
        if old is None or old[0] > candidate[0]:
            return candidate
        if old[0] == candidate[0]:
            return old[0], old[1]+candidate[1], old[2]
        return old

    for start in range(n):
        table = {start: (0, 1, ())}
        for t in range(laps*n):
            key = order[t % n]
            if early:
                # Unit edges. Relax in increasing price, recording all ties.
                todo = set(range(n))
                while todo:
                    u = min(todo, key=lambda x: table[x][0] if x in table else float("inf"))
                    if u not in table:
                        break
                    todo.remove(u)
                    price, count, path = table[u]
                    for v in adj[u]:
                        trial = (price+1, count, path+((t+1, v),))
                        table[v] = merge(table.get(v), trial)
                table.pop(key, None)
            elif key in table:
                price, count, path = table.pop(key)
                for v in adj[key]:
                    trial = (price+1, count, path+((t+1, v),))
                    table[v] = merge(table.get(v), trial)
        if start in table:
            cost, count, path = table[start]
            best = merge(best, (cost, count, (start, path)))
    return best


def squares(adj):
    """Discover four-cycles by common neighbors, without using row indices."""
    result = []
    for a, c in combinations(range(len(adj)), 2):
        for b, d in combinations(sorted(set(adj[a]) & set(adj[c])), 2):
            if a < min(b, d):
                result.append((a, b, c, d))
    return result


def matched(rank, faces):
    return sum(((rank[a] > rank[b]) + (rank[b] > rank[c]) +
                (rank[c] > rank[d]) + (rank[d] > rank[a])) % 2
               for a, b, c, d in faces)


def census():
    """Enumerate all eleven-key orders modulo rotations of score and board."""
    faces = squares(bells())
    hist = Counter()
    rank = [0]*11
    rank[10] = 10
    # Place the hub last and rotate columns to make the first column zero.
    for first in (0, 5):
        rank[first] = 0
        for tail in permutations(i for i in range(10) if i != first):
            for k, v in enumerate(tail, 1):
                rank[v] = k
            hist[matched(rank, faces)] += 55
    return dict(sorted(hist.items()))


def closed_prices(adj, order, limit):
    """Independent search on the number of descents in closed walks."""
    rank = {x: i for i, x in enumerate(order)}
    out = [None]*(limit+1)
    for start in range(len(adj)):
        states = {(start, 0)}
        for cost in range(1, 2*limit+1):
            states = {(v, t+(rank[u] > rank[v])) for u, t in states
                      for v in adj[u] if t <= limit}
            for u, t in states:
                if u == start and 0 < t <= limit:
                    out[t] = min(out[t] or cost, cost)
    return out


class ElevenBells(unittest.TestCase):
    def test_published_play_and_failed_connection(self):
        adj = bells()
        score = hardest()
        self.assertEqual(score, (0, 5, 2, 7, 1, 6, 3, 8, 4, 9, 10))
        cost, count, (start, moves) = solve(adj, score, 3)
        self.assertEqual((cost, count), (4, 3))
        self.assertEqual((start, moves), (3, ((7, 7), (15, 10), (22, 9), (32, 3))))
        position = start
        for t, key in enumerate(score*3, 1):
            if t in dict(moves):
                self.assertEqual(position, key)
                self.assertIn(dict(moves)[t], adj[position])
                position = dict(moves)[t]
            self.assertNotEqual(position, key)
        self.assertEqual(position, start)
        broken = [set(row) for row in adj]
        broken[7].remove(10)
        broken[10].remove(7)
        self.assertEqual(solve(broken, score, 3)[:2], (5, 69))

    def test_order_independent_parity(self):
        for n, h in ((5, 2), (7, 2), (5, 4), (9, 3), (11, 6)):
            adj = bells(n, h)
            faces = squares(adj)
            self.assertEqual(len(faces), n*h)
            usage = Counter(tuple(sorted((u, v))) for face in faces
                            for u, v in zip(face, face[1:]+face[:1]))
            self.assertEqual(set(usage.values()), {2})
            self.assertEqual(2*len(usage), sum(map(len, adj)))
            for row in adj:
                self.assertTrue(all(v not in adj[u] for u, v in combinations(row, 2)))
            self.assertEqual(matched(range(len(adj)), faces), n-2)

    def test_counts_for_sample_orders(self):
        from random import Random
        rng = Random(23)
        for n, h in ((5, 2), (7, 3)):
            adj = bells(n, h)
            faces = squares(adj)
            for _ in range(40):
                score = list(range(len(adj)))
                rng.shuffle(score)
                wins = matched([score.index(i) for i in range(len(adj))], faces)
                self.assertEqual(solve(adj, score, 3)[:2], (4, 3*wins))

    def test_early_gap_count(self):
        from random import Random
        rng = Random(75)
        for n, h in ((5, 2), (7, 2), (5, 3)):
            adj = bells(n, h)
            score = list(range(len(adj)))
            faces = squares(adj)
            for _ in range(10):
                rng.shuffle(score)
                rank = [score.index(i) for i in range(len(adj))]
                total = 0
                for face in faces:
                    if matched(rank, [face]):
                        a, b, c, d = sorted(rank[i] for i in face)
                        total += 3*(b-a)*(c-b)*(d-c)*(a+len(adj)-d)
                self.assertEqual(solve(adj, score, 3, True)[:2], (4, total))

    def test_long_runs(self):
        for n, h in ((5, 2), (7, 3), (9, 2), (5, 4)):
            adj = bells(n, h)
            score = hardest(n, h)
            for r in range(1, 13):
                q, s = divmod(r, 3)
                price, count, _ = solve(adj, score, r)
                self.assertEqual(price, 4*q+2*s)
                if not s:
                    self.assertEqual(count, 3)
        for q in range(1, 5):
            self.assertEqual(solve(bells(), hardest(), 3*q, True)[:2],
                             (4*q, 3*36**q))

    def test_closed_walk_duality(self):
        for n in range(3, 6):
            edges = list(combinations(range(n), 2))
            for k in range(1, len(edges)+1):
                for chosen in combinations(edges, k):
                    adj = [set() for _ in range(n)]
                    for u, v in chosen:
                        adj[u].add(v)
                        adj[v].add(u)
                    order = range(n)
                    cost = closed_prices(adj, order, 4)
                    for r in (1, 2, 3, 4):
                        self.assertEqual(solve(adj, order, r)[0], cost[r])

    def test_early_motion_strictly_helps(self):
        ring = [((x-1) % 5, (x+1) % 5) for x in range(5)]
        self.assertEqual(solve(ring, range(5), 3)[0], 6)
        self.assertEqual(solve(ring, range(5), 3, True)[0], 5)

    def test_input_errors(self):
        for n, h in ((4, 2), (5, 1), (3, 7)):
            with self.assertRaises(ValueError):
                bells(n, h)
        with self.assertRaises(ValueError):
            solve(bells(), (0,)*11, 2)


if __name__ == "__main__":
    if sys.argv[1:] == ["--census"]:
        result = census()
        print(result)
        assert result == {1: 7750160, 3: 19410160, 5: 11138160, 7: 1590160, 9: 28160}
    elif sys.argv[1:] == ["--example"]:
        for early in (False, True):
            print("Early", early, solve(bells(), hardest(), 3, early))
    else:
        unittest.main()
