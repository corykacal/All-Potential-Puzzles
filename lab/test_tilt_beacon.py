"""Independent checks on the nominal CAD incidence and the blind programs."""
from collections import deque
from unittest import TestCase, main

if __package__:
    from .tilt_beacon import BOARD, TARGET, COMMANDS, source, solve
    from .test_tilt_solid import read_board
else:
    from tilt_beacon import BOARD, TARGET, COMMANDS, source, solve
    from test_tilt_solid import read_board


def decoded():
    rooms, links, bounds = read_board(source())
    transitions = {}
    for i, cmd in enumerate(COMMANDS):
        adj = {}
        for a, b in links:
            if a[i//2] != b[i//2]:
                if i % 2:
                    a, b = b, a
                adj[a] = b
        def end(p):
            while p in adj:
                p = adj[p]
            return p
        transitions[cmd] = {p: end(p) for p in rooms}
    return transitions, bounds


def backwards(commands, missed):
    # Accepting starting sets for each suffix, with and without an omission.
    finish = frozenset([TARGET])
    queue = deque([(finish, finish)])
    data = {(finish, finish): (0, 1)}
    while queue:
        safe, plain = queue.popleft()
        length, count = data[safe, plain]
        if safe == BOARD:
            return length, count
        for lookup in commands.values():
            prev = frozenset(p for p, q in lookup.items() if q in plain)
            robust = (frozenset(p for p in plain if lookup[p] in safe)
                      if missed else prev)
            state = robust, prev
            if state not in data:
                data[state] = length+1, count
                queue.append(state)
            elif data[state][0] == length+1:
                data[state] = length+1, count+data[state][1]


class Beacon(TestCase):
    def test_already_at_goal(self):
        for missed in (False, True):
            self.assertEqual(solve([TARGET], missed), {TARGET: ("", 1)})

    def test_programs(self):
        moves, limits = decoded()
        self.assertEqual(limits, [(-9, -9, -9), (45, 45, 27)])
        self.assertEqual(frozenset(moves["X"]), BOARD)
        for missed, word, count in ((False, "zyxZyXzYXZ", 1),
                                    (True, "zyzxZyxZXyXzYzYXXZZ", 16)):
            self.assertEqual(solve(BOARD, missed)[TARGET], (word, count))
            self.assertEqual(backwards(moves, missed), (len(word), count))
            for omission in range(-1, len(word)):
                states = BOARD
                for i, token in enumerate(word):
                    if i != omission:
                        states = {moves[token][p] for p in states}
                self.assertEqual(states == {TARGET}, omission == -1 or missed)

    def test_split_planes(self):
        rooms, links, _ = read_board(source())
        parts = [read_board(source(i)) for i in range(3)]
        self.assertEqual(set(rooms), set().union(*(set(p[0]) for p in parts)))
        self.assertEqual(set(links), set().union(*(set(p[1]) for p in parts)))
        self.assertEqual([(a[2], b[2]) for _, _, (a, b) in parts],
                         [(-9, 0), (0, 18), (18, 27)])

    def test_plates(self):
        # Each pair of plates faces one occupied level, from below and above.
        for i in range(4):
            code = source(plate=i)
            rooms, links, (lo, hi) = read_board(code)
            self.assertEqual((lo[2], hi[2]), (9*(i-1), 9*i))
            self.assertEqual(hi[2]-lo[2], 9)
            self.assertIn("rotate([180,0,0])" if i % 2 else "translate(-low)", code)
            plane = i//2
            self.assertEqual({p for p in rooms if p[2] == plane},
                             {p for p in BOARD if p[2] == plane})
            vertical = [(a, b) for a, b in links if a[2] != b[2]]
            self.assertEqual({a[:2] for a, _ in vertical},
                             {(0, 0), (1, 0), (2, 1), (0, 2)}
                             if i in (1, 2) else set())
        for args in (dict(plate=4), dict(plate=-1), dict(plate=0, slab=0)):
            with self.assertRaises(ValueError):
                source(**args)


if __name__ == "__main__":
    main()
