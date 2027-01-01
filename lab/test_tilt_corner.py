"""Independent search, deletion and nominal plate checks for tilt_corner."""
from collections import deque
from itertools import product
from unittest import TestCase, main

if __package__:
    from .tilt_corner import bypass, toward, compress, best, plate
    from .test_tilt_solid import read_board
else:
    from tilt_corner import bypass, toward, compress, best, plate
    from test_tilt_solid import read_board


def maps(cells):
    buttons = {}
    for c, (dx, dy) in zip('XYxy', ((1, 0), (0, 1), (-1, 0), (0, -1))):
        buttons[c] = {}
        for p in cells:
            x, y = p
            while (x+dx, y+dy) in cells:
                x += dx
                y += dy
            buttons[c][p] = x, y
    return buttons


def advance(row, table):
    return tuple(frozenset(table[x] for x in cells) |
                 (row[i-1] if i else frozenset())
                 for i, cells in enumerate(row))


def prices(buttons, k, alphabet='XYxy'):
    start = (frozenset(buttons['X']),)*(k+1)
    todo = deque([(start, 0)])
    seen = {start}
    optimum = {}
    while todo:
        row, length = todo.popleft()
        if len(row[-1]) == 1:
            optimum.setdefault(next(iter(row[-1])), length)
        for c in alphabet:
            nxt = advance(row, buttons[c])
            if nxt not in seen:
                seen.add(nxt)
                todo.append((nxt, length+1))
    return optimum


def census():
    positions = list(product(range(3), repeat=2))
    total = planar = outside = 0
    for mask in range(1, 1 << 9):
        cells = {p for i, p in enumerate(positions) if mask >> i & 1}
        if any(len({p[j] for p in cells}) == 1 for j in range(2)):
            continue
        buttons = maps(cells)
        full = [prices(buttons, k) for k in (0, 1)]
        for goal, plain in full[0].items():
            total += 1
            required = {('XY' if p[j] < goal[j] else 'xy')[j]
                        for p in cells for j in range(2) if p[j] != goal[j]}
            h = None
            if len(required) == 2:
                h = prices(buttons, 0, ''.join(sorted(required))).get(goal)
                flipped = {(-abs(p[0]-goal[0]), -abs(p[1]-goal[1]))
                           for p in cells}
                result = toward(flipped, (0, 0))
                assert (None if result is None else len(result)) == h
            if h is None:
                outside += 1
            else:
                planar += 1
                assert plain <= h
            for k in (0, 1):
                cost = full[k][goal]
                limit = 3*(k+1)
                if h is None:
                    assert cost >= limit
                else:
                    assert min(limit, h+2*k) <= cost <= h+2*k
    return total, planar, outside


class Corner(TestCase):
    def test_census(self):
        self.assertEqual(census(), (772, 424, 348))

    def test_costs(self):
        for h in range(3, 13):
            cells, goal = bypass(h)
            buttons = maps(cells)
            self.assertEqual(len(toward(cells, goal)), h)
            for k in range(12):
                w = best(h, k)
                self.assertEqual(len(w), min(3*(k+1), h+2*k))
                row = (frozenset(cells),)*(k+1)
                for c in w:
                    row = advance(row, buttons[c])
                self.assertEqual(row[-1], {goal})
                if h <= 6 and k <= 2:
                    self.assertEqual(prices(buttons, k)[goal], len(w))

    def test_blocks(self):
        cells, _ = bypass(5)
        buttons = maps(cells)

        def end(w):
            row = tuple(cells)
            for c in w:
                row = tuple(buttons[c][p] for p in row)
            return row

        for n in range(2, 8):
            k = (n-2)//2
            for w in product('XxYy', repeat=n):
                if sum(c.islower() for c in w) > k:
                    continue
                erased, word = compress(w, k)
                self.assertEqual(len(word), n-2*k)
                self.assertTrue(word[:-1].isupper())
                self.assertEqual(end(c for i, c in enumerate(w) if i not in erased),
                                 end(word))

    def test_plates(self):
        for h in (4, 5):
            cells, _ = bypass(h)
            for index in (0, 1):
                rooms, links, (lo, hi) = read_board(plate(h, index))
                self.assertEqual(set(rooms), {(x, y, 0) for x, y in cells})
                self.assertEqual(hi[2]-lo[2], 9)
                self.assertEqual(len(links), sum(
                    ((x+1, y) in cells) + ((x, y+1) in cells) for x, y in cells))

        with self.assertRaises(ValueError):
            bypass(2)
        with self.assertRaises(ValueError):
            compress('xx', 0)


if __name__ == '__main__':
    main()
