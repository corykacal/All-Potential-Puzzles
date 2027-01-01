"""Independent graph, reset and component checks for the inverse-growth family."""
from collections import Counter, deque
import unittest

if __package__:
    from .inverse_growth import Board
    from .tilt_router import MACROS, MOVES, binary_router, slide
else:
    from inverse_growth import Board
    from tilt_router import MACROS, MOVES, binary_router, slide


def winning_words(board, marks):
    """Exhaust every legal short-edge choice, allowing backtracking."""
    frontier = [(v,) for v in marks if board.decode(v)[1::2] == ('P', 0)]
    for _ in range(board.steps):
        frontier = [w+(v,) for w in frontier for v in board.neighbors[w[-1]]]
    return {w for w in frontier if w[-1] in marks and
            board.decode(w[-1])[1::2] == ('P', 4*board.steps)}


def triangles(board, source):
    """Count triangles in a connected short-edge component."""
    pending = [source]
    reached = set(pending)
    total = 0
    while pending:
        v = pending.pop()
        for w in board.neighbors[v]:
            total += len(board.neighbors[v] & board.neighbors[w])
            if w not in reached:
                pending.append(w)
                reached.add(w)
    return len(reached), total//6


class GrowthTest(unittest.TestCase):
    def test_equitable_banks(self):
        for steps in (2, 4, 8):
            board = Board(steps)
            signatures = {}
            for v, row in enumerate(board.neighbors):
                i, bank, copy, u = board.decode(v)
                self.assertEqual(len(row), 4)
                self.assertNotIn(v, row)
                self.assertTrue(all(v in board.neighbors[w] for w in row))

                def block(pos):
                    if pos < board.core+2:
                        return pos
                    return 'connector' if pos < board.core+5 else 'hidden'

                histogram = Counter(block(board.decode(w)[-1]) for w in row)
                self.assertEqual(signatures.setdefault((i, block(u)), histogram), histogram)
            for i in range(steps):
                p = triangles(board, board.vertex(i, 'P', 0))
                q = triangles(board, board.vertex(i, 'Q', 1))
                self.assertEqual(q[0], board.size)
                self.assertEqual(p, (board.size, q[1]+2))

    def test_contacts_and_solution(self):
        b = Board(4)
        contacts = list(map(set, b.openings()))
        self.assertEqual(set.union(*contacts), set(range(3*b.n)))
        for v, c in enumerate(contacts):
            self.assertEqual(len(c), 5)
            self.assertEqual(c & set(range(b.n)), {v})
            self.assertEqual({w for w, d in enumerate(contacts) if len(c ^ d) == 8},
                             b.neighbors[v])
        for target in range(16):
            marks = b.home(target)
            actual = winning_words(b, marks)
            self.assertEqual(len(actual), target)
            self.assertEqual(actual, {tuple(b.solve(target, r)) for r in range(target)})
            for word in actual:
                tour = [marks]+[contacts[w] for w in word]+[marks]
                price = len(word)+2+sum(len(a ^ c) for a, c in zip(tour, tour[1:]))
                self.assertEqual(price, b.budget())
        self.assertEqual(b.solve(11, 3), [372, 376, 380, 384, 388])
        self.assertNotIn(388, b.home(3))

    def test_all_tilts(self):
        for t in (2, 4, 6):
            board = Board(t)
            pair, _ = board.tilt(0)
            maze = binary_router(*pair)
            pads = maze.pads
            self.assertEqual(len(pads), (t+1)*(t+2)//2+t)
            self.assertEqual(maze.audit(), 168*len(pads))
            # Count shortest command strings by sliding in the actual open voxel set.
            dist, ways = {pads[0]: 0}, Counter({pads[0]: 1})
            queue = deque([pads[0]])
            while queue:
                v = queue.popleft()
                for move in MOVES:
                    w = slide(maze.cells, v, move)
                    if w not in dist:
                        dist[w] = dist[v]+1
                        queue.append(w)
                    if dist[w] == dist[v]+1:
                        ways[w] += ways[v]
            for target in range(1 << t):
                other, goals = board.tilt(target)
                self.assertEqual(other, pair)
                marked = {pads[j] for j in goals}
                self.assertEqual(len(marked), t)
                best = min(map(dist.get, marked))
                count = sum(ways[x] for x in marked if dist[x] == best)
                self.assertEqual(best, 8*t if target else 8*(t+1))
                self.assertEqual(count, target if target else 2*((1 << t)-1))
                if target:
                    encoded = [board.tilt_word(target, r) for r in range(target)]
                    self.assertEqual(len(set(encoded)), count)
                    for bits in encoded:
                        v = pads[0]
                        for digit in bits:
                            for move in MACROS[int(digit)]:
                                v = slide(maze.cells, v, move)
                        self.assertIn(v, marked)

    def test_two_observers(self):
        for t in [2, 4, 6]:
            b = Board(t)
            cap = b.budget(True)
            before = b.births(b.home(0, True), cap)
            normal = b.births(b.home(0), b.budget()+22)
            for target in range(1 << t):
                after = b.births(b.home(target, True), cap)
                self.assertEqual(after, before+Counter({cap: 2*target}))
                self.assertEqual(normal, b.births(b.home(target), b.budget()+22))

    def test_bad_requests(self):
        for steps in [-2, 0, 1, 3]:
            with self.assertRaises(ValueError):
                Board(steps)
        b = Board(4)
        for target, rank in [(0, 0), (5, 5), (16, 0), (1, -1), (-1, 0)]:
            with self.assertRaises(ValueError):
                b.solve(target, rank)


if __name__ == '__main__':
    unittest.main()
