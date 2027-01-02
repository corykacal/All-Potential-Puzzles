"""Exact checks of the turning-prism construction in research/travel/rotor.md."""
from fractions import Fraction as F
from itertools import pairwise
import unittest

if __package__:
    from .test_universal_compile import make_board
else:
    from test_universal_compile import make_board


def sample_arc(q):
    """Rational points on the first quadrant of the unit circle."""
    return [((q*q-i*i)/F(q*q+i*i), 2*i*q/F(q*q+i*i)) for i in range(q+1)]


def replay(j, unit, tuned):
    edges = [(i, i+1, (i % 2, 2, 0)) for i in range(j)]
    a = F(1, 100*(2*j+2))
    r, h, eps = a/4, a/5, a/40
    s, t = (v*eps for v in unit)
    board = make_board(j+1, edges, 0, tune=(r, r, h) if tuned else (0, 0, 0))
    # Unfold the visited rooms and connecting shafts from the generated board.
    n = 4*j
    rooms = [('station', 0)]
    shafts = [('tip', 0)]
    for k in range(n):
        name = divmod(k, 4)
        p, q, _, _ = board.rows[name]
        rooms.extend([('row', name), ('station', q)])
        shafts.extend([('shaft', name, p), ('shaft', name, q)])
    shafts.append(('tip', j))
    start, finish = board.centers
    xs, ys = [start[0]], [start[1]]
    for k, room in enumerate(rooms[1:-1]):
        dim = 1-k % 2
        lo, hi = board.boxes[room][dim]
        gain = (s, t)[dim]
        pos = lo+r-gain if (k//2) % 2 == 0 else hi-r+gain
        (xs, ys)[dim].append(pos)
    xs.append(finish[0])
    ys.append(finish[1])

    def sign(k):
        return 1 if k % 2 else -1

    def fits(box, x, y, dx, dy):
        assert dx*dx+dy*dy == eps*eps
        for (lo, hi), c in zip(box[:2], (x+dx, y+dy)):
            assert lo+r <= c <= hi-r

    positions = []
    for k, key in enumerate(shafts):
        col, row = k//2, (k+1)//2
        x, y = xs[col], ys[row]
        dx, dy = sign(col)*s, sign(row)*t
        shaft = board.boxes[key]
        fits(shaft, x, y, dx, dy)
        positions.append((x, y, dx, dy))

    # The adjacent room must contain both poses and a turn through
    # the middle of the favorable arc. The shaft footprint spans both levels.
    zs = [start[2]]
    for k, (key, (left, right)) in enumerate(zip(rooms, pairwise(positions))):
        box = board.boxes[key]
        fits(box, *left)
        fits(box, *right)
        x, y = (F(u+v, 2) for u, v in zip(left[:2], right[:2]))
        if k % 2:
            fits(box, x, y, 0, sign((k+1)//2)*eps)
            zs.append(box[2][0]+h)
        else:
            fits(box, x, y, sign(k//2)*eps, 0)
            zs.append(-h)
    zs.append(finish[2])

    def var(values):
        return sum(abs(v-u) for u, v in pairwise(values))

    cost = (var([p[0] for p in positions]), var([p[1] for p in positions]), var(zs))
    base = tuple(c+2*sum(w[i] for _, _, w in edges) for i, c in enumerate(board.costs))
    if not tuned:
        base = (base[0]+(8*j-2)*r, base[1]+8*j*r, base[2]+(16*j+2)*h)
    return tuple((b-v)/eps for b, v in zip(base, cost))


class Rotor(unittest.TestCase):
    def test_support_and_motion(self):
        for tuned in (False, True):
            for j in (1, 2, 4):
                for s, t in sample_arc(8):
                    self.assertEqual(replay(j, (s, t), tuned), (2*(4*j-1)*s, 8*j*t, 0))

    def test_independent_angles(self):
        # Maximize the equal-weight savings by dynamic programming over
        # independently chosen column improvements. Row i is limited by
        # whichever of its two incident core visits allows less improvement.
        grid = sample_arc(8)
        scores = {x: x+y for x, y in grid}
        for _ in range(2):
            scores = {u: max(scores[x]+u+min(v, y) for x, y in grid) for u, v in grid}
        savings = max(2*(scores[x]+y) for x, y in grid)
        self.assertEqual(savings, 10)
        self.assertLess(savings, 6+8)


if __name__ == '__main__':
    unittest.main()
