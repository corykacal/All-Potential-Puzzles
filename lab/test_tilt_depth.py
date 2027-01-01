"""Exhaustive small tilt compilers, independent physical and table searches."""
from collections import Counter, deque
from itertools import product
from random import Random
import unittest

if __package__:
    from .tilt_depth import commands, compile_maze, decode, shift, slide
else:
    from tilt_depth import commands, compile_maze, decode, shift, slide


def axes(d):
    return tuple(s*i for i in range(1, d+1) for s in (1, -1))


def search(start, alphabet, move):
    queue, found = deque([start]), {start: ((), 1)}
    while queue:
        at = queue.popleft()
        history, count = found[at]
        for a in alphabet:
            nxt = tuple(move(x, a) for x in at)
            if nxt not in found:
                queue.append(nxt)
                found[nxt] = history+(a,), count
            elif len(found[nxt][0]) == len(history)+1:
                word, old = found[nxt]
                found[nxt] = word, old+count
    return found


class TiltDepth(unittest.TestCase):
    def audit(self, table, d, **kwargs):
        maze = compile_maze(table, d, **kwargs)
        n = len(table)
        k = next(k for k in range(1, n+1) if k**(d-1) >= n)
        sizes = Counter(q for row in table for q in row)
        blocks = sum((a+k**j-1)//k**j for j in range(1, d-1) for a in sizes.values())
        self.assertEqual(maze.audit(), 2*d*((4*d+4)*n+2*blocks))
        for (i, bit), path in maze.paths.items():
            self.assertEqual(path[0], maze.pads[i])
            self.assertEqual(path[-1], maze.pads[table[i][bit]])
        return maze

    def test_all_small_tables(self):
        for n in (1, 2, 3):
            for row in product(range(n), repeat=2*n):
                table = list(zip(row[::2], row[1::2]))
                self.audit(table, 3)

    def test_arbitrary_dimensions(self):
        rng = Random(58)
        for d in range(2, 7):
            for n in (1, 7, 27):
                for table in ([(i, i) for i in range(n)], [(0, 0)]*n,
                              [(rng.randrange(n), rng.randrange(n)) for _ in range(n)]):
                    self.audit(table, d)
                    self.audit(table, d, force_balance=True)
        for n in (103, 206):
            self.audit([(i % 3, 0) for i in range(n)], 3)

    def test_malformed_words_and_distances(self):
        for table in ([(1, 0), (2, 0), (0, 2)], [(0, 0)]*5,
                      [(1, 2), (2, 0), (0, 1)], [(0, 0), (1, 1), (2, 2)],
                      [(1, 0), (2, 1), (3, 2), (0, 0)]):
            binary = search(tuple(range(len(table))), (0, 1), lambda i, b: table[i][b])
            for d in (2, 3, 4):
                maze = compile_maze(table, d)
                free = maze.cells()
                ports = {p: i for i, p in enumerate(maze.pads)}
                real = search(maze.pads, axes(d), lambda p, a: slide(free, p, a))
                complete = {}
                for here, (moves, count) in real.items():
                    for a in ((),)+tuple((j,) for j in axes(d)):
                        after = tuple(slide(free, p, a[0]) for p in here) if a else here
                        bits, ready = decode(d, moves+a)
                        self.assertTrue(all((p in ports) == ready for p in after))
                        if ready:
                            image = tuple(range(len(table)))
                            for b in bits:
                                image = tuple(table[i][b] for i in image)
                            self.assertEqual(tuple(ports[p] for p in after), image)
                            if not a:
                                self.assertEqual(moves, sum((commands(d, b) for b in bits), ()))
                                complete[image] = len(moves), count
                self.assertEqual(complete, {i: (2*d*len(w), c)
                                            for i, (w, c) in binary.items()})
                gather = min((len(w) for arr, (w, _) in real.items()
                              if len(set(arr)) == 1), default=None)
                reset = min((len(w) for arr, (w, _) in binary.items()
                             if len(set(arr)) == 1), default=None)
                if reset is None:
                    self.assertIsNone(gather)
                else:
                    self.assertLessEqual(2*d*(reset-1)+d+2, gather)
                    self.assertLessEqual(gather, 2*d*reset)
                if d == 3 and len(table) == 3 and table[0] == (1, 0):
                    self.assertEqual((len(free), gather, reset), (349, 17, 3))
                if d == 3 and len(table) == 5:
                    self.assertEqual(gather, 6)

    def test_connected_and_first_returns(self):
        for d in (2, 3, 4):
            for table in ([(i, i) for i in range(11)], [(i % 4, 0) for i in range(15)]):
                maze = compile_maze(table, d)
                cells, ports = maze.cells(), set(maze.pads)
                rest = set(cells)
                todo = [rest.pop()]
                for p in todo:
                    for a in axes(d):
                        q = shift(p, a)
                        if q in rest:
                            rest.remove(q)
                            todo.append(q)
                self.assertFalse(rest)
                for i, port in enumerate(maze.pads):
                    todo, seen, reached = [port], set(), set()
                    for p in todo:
                        for a in axes(d):
                            q = slide(cells, p, a)
                            if q in ports:
                                reached.add(q)
                            elif q not in seen:
                                seen.add(q)
                                todo.append(q)
                    self.assertEqual(reached, {port, *(maze.pads[j] for j in table[i])})

    def test_blocking_permutations(self):
        table = [(1, 1), (2, 0), (3, 2), (4, 3), (0, 4)]
        maze = compile_maze(table)
        free = maze.cells()
        states = search(maze.pads, axes(3), lambda p, a: slide(free, p, a))
        goal = tuple(maze.pads[i] for i in (0, 1, 4, 2, 3))
        self.assertEqual((len(free), len(states)), (781, 2160))
        self.assertEqual((len(states[goal][0]), states[goal][1]), (66, 2))
        actual = maze.pads
        for bit in "00001010000":
            for a in commands(3, int(bit)):
                actual = tuple(slide(free, p, a) for p in actual)
        self.assertEqual(actual, goal)
        for state in states:
            for a in axes(3):
                # Distinct single-ball endpoints certify disjoint motion lines.
                self.assertEqual(len({slide(free, p, a) for p in state}), 5)

    def test_phase_counts(self):
        for d in range(2, 6):
            for table in ([(0, 0), (1, 1)], [(1, 1), (0, 0)],
                          [(1, 1), (2, 0), (0, 2)]):
                maze = compile_maze(table, d)
                free = maze.cells()
                for start in ((0,), tuple(range(len(table)))):
                    abstract = search(start, (0, 1), lambda i, b: table[i][b])
                    actual = search(tuple(maze.pads[i] for i in start), axes(d),
                                    lambda p, a: slide(free, p, a))
                    self.assertEqual(len(actual), 6*d*len(abstract))

    def test_command_series(self):
        # Count physical words between marked cells using only cell moves.
        # For an identity table A(t)=1/(1-t-t), so P=S/(1-2B).
        for d in (2, 3, 4):
            maze = compile_maze([(0, 0)], d)
            cells, start = maze.cells(), maze.pads[0]
            q = 2*d
            maximum = 40

            def mul(f, g):
                return [sum(f[i]*g[j-i] for i in range(max(0, j-len(g)+1),
                                                        min(j+1, len(f))))
                        for j in range(maximum+1)]

            inv = [1, 2*q-4]
            while len(inv) <= maximum:
                inv.append((2*q-4)*inv[-1]-((q-2)**2-2)*inv[-2])
            expected = mul(inv, [1, 1-q])
            bit = mul(inv, [0]*q+[1])
            for _ in range(q-2):
                bit = mul(bit, mul(inv, [1, 2-q]))
            at = Counter({start: 1})
            for j in range(maximum+1):
                expected[j] += 2*sum(bit[i]*expected[j-i] for i in range(q, j+1))
                self.assertEqual(expected[j], at[start])
                nxt = Counter()
                for p, ways in at.items():
                    for a in axes(d):
                        nxt[slide(cells, p, a)] += ways
                at = nxt

    def test_broken_board(self):
        maze = compile_maze([(0, 0)])
        maze.segments = maze.segments[1:]
        with self.assertRaises(AssertionError):
            maze.audit()
        for table in ([], [(1, 0)], [(True, 0)], [(0,)]):
            with self.assertRaises(ValueError):
                compile_maze(table)


if __name__ == "__main__":
    unittest.main()
