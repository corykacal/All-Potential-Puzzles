"""Local voxel checks and complete synchronized search for tilt_space.py."""
from collections import deque
from itertools import product
from random import Random
import sys
import unittest

if __package__:
    from .tilt_space import DIRECTIONS, commands, compile_maze, decode, shift, slide
else:
    from tilt_space import DIRECTIONS, commands, compile_maze, decode, shift, slide

FULL = '--full' in sys.argv
if FULL:
    sys.argv.remove('--full')


def search(start, alphabet, move):
    records = {start: ()}
    todo = deque([start])
    while todo:
        s = todo.popleft()
        for a in alphabet:
            t = tuple(move(p, a) for p in s)
            if t not in records:
                records[t] = records[s]+(a,)
                todo.append(t)
    return records


def gathered(records):
    return min((len(w) for s, w in records.items() if len(set(s)) == 1), default=None)


class TiltSpace(unittest.TestCase):
    def audit(self, table):
        m = compile_maze(table)
        m.check()
        for (q, bit), path in m.routes.items():
            self.assertEqual(path[-1], m.states[table[q][bit]])
        return m

    def test_local_turns(self):
        for n in range(1, 4 if FULL else 3):
            for a in product(range(n), repeat=2*n):
                self.audit(list(zip(a[::2], a[1::2])))
        rng = Random(2027)
        for n in (5, 9, 17, 32, 47):
            self.audit([(0, 0)]*n)
            self.audit([(rng.randrange(n), rng.randrange(n)) for _ in range(n)])

    def test_synchronized_moves(self):
        for table in ([(0, 0)], [(1, 0), (2, 0), (0, 2)],
                      [(0, 1), (2, 2), (1, 0)], [(1, 1), (0, 0), (2, 2)],
                      [(1, 0), (2, 1), (3, 2), (0, 0)], [(0, 0)]*5):
            m = self.audit(table)
            state = {p: i for i, p in enumerate(m.states)}
            free = m.voxels()
            abstract = search(tuple(range(len(table))), (0, 1), lambda q, b: table[q][b])
            physical = search(m.states, DIRECTIONS, lambda p, d: slide(free, p, d))
            complete = {}
            for positions, moves in physical.items():
                bits, at_state = decode(moves)
                self.assertTrue(all((p in state) == at_state for p in positions))
                if at_state:
                    image = tuple(state[p] for p in positions)
                    complete[image] = len(moves)
                    self.assertEqual(moves, sum((commands(b) for b in bits), ()))
                for d in DIRECTIONS:
                    bits, ready = decode(moves+(d,))
                    after = tuple(slide(free, p, d) for p in positions)
                    self.assertTrue(all((p in state) == ready for p in after))
                    if ready:
                        expected = tuple(range(len(table)))
                        for b in bits:
                            expected = tuple(table[q][b] for q in expected)
                        self.assertEqual(after, tuple(m.states[q] for q in expected))
            self.assertEqual(complete, {q: 11*len(w) for q, w in abstract.items()})
            r, g = gathered(abstract), gathered(physical)
            if r in (None, 0):
                self.assertEqual(g, r)
            else:
                self.assertIn(g, (11*r-6, 11*r-5))

    def test_connected(self):
        for n in (1, 2, 7, 25):
            m = self.audit([(q, q) for q in range(n)])
            rest = m.voxels()
            todo = [rest.pop()]
            while todo:
                p = todo.pop()
                for d in DIRECTIONS:
                    t = shift(p, d)
                    if t in rest:
                        rest.remove(t)
                        todo.append(t)
            self.assertFalse(rest)

    def test_invalid(self):
        for table in ([], [(0,)], [(-1, 0)], [(0, 1)], [(0, 0, 0)]):
            with self.assertRaises(ValueError):
                compile_maze(table)
        with self.assertRaises(ValueError):
            decode(('+z', 'jump'))


if __name__ == '__main__':
    unittest.main()
