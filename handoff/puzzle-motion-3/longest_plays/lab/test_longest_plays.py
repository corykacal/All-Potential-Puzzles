"""Independent checks for research/longest_plays.md."""
import random
import unittest
from collections import deque

from longest_plays import (NINE, SEVENTY, account, cells, distance, four_places, plays, snake,
                           used)


def flood(legal, k, start):
    back, queue = {start: None}, deque([start])
    while queue:
        p = queue.popleft()
        for i in range(len(p)):
            for a in (p[i] - 1, p[i] + 1):
                q = p[:i] + (a,) + p[i + 1:]
                if 0 <= a < k and q not in back and legal(q):
                    back[q] = p
                    queue.append(q)
    return back, p


class LongestPlays(unittest.TestCase):
    def account(self, play, k):
        length, seen, missed, paid, most = account(play, k)
        n = len(play[0])
        self.assertLessEqual(most, 2)
        self.assertLessEqual(length, 2 * seen - 2 + paid)
        self.assertLessEqual(length, 2 * (k - 1) ** n - 2)
        c = cells(play)
        for t, p in enumerate(play):
            self.assertTrue(all(p[i] - c[t][i] in (0, 1) for i in range(n)))
            for u, q in enumerate(play):
                if all(q[i] - c[t][i] in (0, 1) for i in range(n)):
                    self.assertEqual(abs(t - u), sum(a != b for a, b in zip(p, q)))

    def test_all_plays(self):
        for n, k, best in ((1, 3, 2), (2, 3, 6), (3, 3, 14), (1, 4, 3), (2, 4, 10)):
            longest = 0
            for play in plays(n, k):
                self.account(play, k)
                longest = max(longest, len(play) - 1)
            self.assertEqual(longest, best)

    def test_random_machines(self):
        dice = random.Random(5)
        for _ in range(1500):
            n, k = dice.choice(((3, 4), (4, 3), (5, 3), (3, 5)))
            start = tuple(dice.randrange(k) for _ in range(n))
            share = dice.choice((.05, .1, .2, .3))
            bad = {(i, j, a, b) for i in range(n) for j in range(i) for a in range(k)
                   for b in range(k) if dice.random() < share and (a, b) != (start[i], start[j])}
            back, p = flood(lambda q: all((i, j, q[i], q[j]) not in bad
                                          for i in range(n) for j in range(i)), k, start)
            play = []
            while p is not None:
                play.append(p)
                p = back[p]
            self.account(play, k)

    def test_rings_reach_the_bound(self):
        track = [()]
        for n in range(1, 8):
            track = ([p + (0,) for p in track] + [track[-1] + (1,)] +
                     [p + (2,) for p in reversed(track)])
            self.assertEqual(len(track) - 1, 2 * (2 ** n - 1))
            if n < 6:
                self.assertEqual(distance(used(track), 3, track[0], track[-1], 10 ** 6),
                                 2 * (2 ** n - 1))
                self.assertEqual(len(set(cells(track))), 2 ** n)

    def walk(self, bad, k, start, goal):
        """Flood the legal poses. Return the number of moves and whether they form one track."""
        n = len(start)
        back, _ = flood(lambda q: all((i, j, q[i], q[j]) not in bad
                                      for j in range(n) for i in range(j)), k, start)
        play, p = [], goal
        while p is not None:
            play.append(p)
            p = back[p]
        self.account(play, k)
        return len(play) - 1, len(back)

    def test_four_places(self):
        for n in range(1, 7):
            moves, poses = self.walk(four_places(n)[0], 4, *four_places(n)[1:])
            self.assertEqual(moves, (n + 4) * 2 ** (n - 1) - 2)
            self.assertEqual(poses, moves + 1)
        self.assertEqual(self.walk(NINE[0], 4, *NINE[1:]), (28, 34))
        self.assertEqual(self.walk(SEVENTY[0], 4, *SEVENTY[1:])[0], 70)

    def test_two_bars(self):
        self.assertEqual([snake(k) for k in range(2, 8)], [2, 6, 10, 16, 23, 32])


if __name__ == "__main__":
    unittest.main()
