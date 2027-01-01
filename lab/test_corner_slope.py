"""Signed state search and constructors from the corner slope theorem."""
from itertools import product
from math import comb
from unittest import TestCase, main

if __package__:
    from .tilt_corner import best, bypass
    from .test_tilt_corner import advance
else:
    from tilt_corner import best, bypass
    from test_tilt_corner import advance


def retreat():
    layers = ('o.. o.. ...', 'o.. oo. ...', 'ooo .oo ..G')
    cells = {(x, y, z) for z, layer in enumerate(layers)
             for y, row in enumerate(layer.split())
             for x, ch in enumerate(row) if ch != '.'}
    return cells, (2, 2, 2)


def tower(h, d):
    """h=None builds the sharp two-sink example."""
    if d < 2:
        raise ValueError('Two planar axes required')
    if h is None:
        board, g = {(0, 0), (1, 0), (0, 1), (0, 2), (1, 2)}, (1, 2)
    else:
        board, g = bypass(h)
    cells = {p+(0,)*(d-2) for p in board}
    cells.update(g+(1,)*i+(0,)*(d-2-i) for i in range(1, d-1))
    return cells, g+(1,)*(d-2)


def engine(board):
    cells, goal = board
    alphabet = 'XYZUVW'[:len(goal)]
    assert len(alphabet) == len(goal)
    table = {}
    for j, c in enumerate(alphabet):
        for a, v in ((c, 1), (c.lower(), -1)):
            dst = table[a] = {}
            for point in cells:
                p = point
                while True:
                    q = p[:j]+(p[j]+v,)+p[j+1:]
                    if q not in cells:
                        break
                    p = q
                dst[point] = p
    return table


def search(board, k, positive=False):
    """Find optimum and count all shortest scripts without a length bound."""
    cells, goal = board
    table = engine(board)
    front = {(frozenset(cells),)*(k+1): 1}
    seen = set()
    length = 0
    while front:
        ways = sum(n for row, n in front.items() if row[-1] == {goal})
        if ways:
            return length, ways
        seen.update(front)
        nxt = {}
        for c, moves in table.items():
            if positive and c.islower():
                continue
            for row, n in front.items():
                dest = advance(row, moves)
                if dest not in seen:
                    nxt[dest] = nxt.get(dest, 0)+n
        front = nxt
        length += 1
    return None


def reaches(board, k, script):
    table = engine(board)
    row = (frozenset(board[0]),)*(k+1)
    for c in script:
        row = advance(row, table[c])
    return row[-1] == {board[1]}


class Slope(TestCase):
    def test_retreat(self):
        board = retreat()
        self.assertEqual(len(board[0]), 11)
        self.assertEqual([''.join(w) for w in product('XYZxyz', repeat=4)
                          if reaches(board, 0, w)], ['yZXY'])
        for k in range(9):
            n = k+1
            for j in range(n):
                w = 'y'+'ZX'*k+'Z'+'Y'*j+'X'+'Y'*(n-j)
                self.assertTrue(reaches(board, k, w))
            self.assertTrue(reaches(board, k, 'ZX'*(n+1)+'Y'*n))
            if k <= 2:
                self.assertEqual(search(board, k), (3*k+4, n))
                self.assertEqual(search(board, k, True),
                                 (3*k+5, comb(3*n, n)//(2*n+1)))

    def test_tower(self):
        for h, d in product([None, 3, 4, 5, 6], range(2, 6)):
            board = tower(h, d)
            for k in range(7):
                word = best(h, k) if h else ''.join(c*(k+1) for c in 'xYX')
                word += ''.join(c*(k+1) for c in 'ZUV'[:d-2])
                self.assertTrue(reaches(board, k, word))
                if d == 3 and k <= 1:
                    self.assertEqual(search(board, k)[0], len(word))

    def test_product(self):
        a, g = bypass(3)
        b, h = bypass(4)
        board = {p+q for p in a for q in b}, g+h
        for k in range(5):
            w = best(3, k)+best(4, k).translate(str.maketrans('XYxy', 'ZUzu'))
            self.assertTrue(reaches(board, k, w))
            self.assertEqual(len(w), min(6*k+6, 4*k+7))


if __name__ == '__main__':
    main()
