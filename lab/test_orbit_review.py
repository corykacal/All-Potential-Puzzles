"""Four translated copies of a common simplex for stochastic threshold tests.

Construction and exact regression tests for research/gates/orbit_review.md.
"""
from fractions import Fraction as Q
from itertools import product
import unittest

if __package__:
    from .orbit_gate import Orbit
    from .signed_orbit import full_rank
    from .test_congruent_orbit import affine_rank
else:
    from orbit_gate import Orbit
    from signed_orbit import full_rank
    from test_congruent_orbit import affine_rank

A, B, C, R = range(4)
ARROWS = ((R, A), (A, B), (A, C), (B, C), (B, R), (C, R))
ALPHA, SCALE = Q(1, 256), Q(1, 8)
BASE = 128
CODES = ("0", "1", "20", "21", "22")
ROUTES = ((C, R, A), (B, C, R, A), (B, R, A))


def spell(symbols, copies=1):
    if not symbols or any(i not in range(5) for i in symbols) or copies < 1:
        raise ValueError("Use nonempty words over 0..4 and positive repetitions")
    digits = "".join(CODES[i] for i in symbols)
    block = (A,) + sum((ROUTES[int(b)] for b in reversed(digits)), ())
    seq = block + ((B,)+block)*(copies-1)
    return seq if len(seq) % 2 else seq+(B,)


def apply(matrix, col):
    return tuple(sum(a*b for a, b in zip(row, col, strict=True)) for row in matrix)


class FourGate:
    def __init__(self, matrices, start, output, cut=Q(1, 6)):
        g = Orbit(matrices, start, output, cut)
        if g.k != 5 or g.n > 6:
            raise ValueError("Five matrices with up to six states required")
        self.n, self.matrices, self.pi, self.s = g.n, g.matrices, g.pi, tuple(a-g.cut for a in g.f)
        self.d = 10*g.n+5
        self.zero = (Q(0),)*(2*g.n)
        self.t = tuple(Q(1, 2)+SCALE*a for a in self.s)

    def payload(self, tail, head, y, prototype=False):
        n = self.n
        a, b = (tuple(v-1 for v in group) for group in (y[:n], y[n:]))
        if tail == A:
            t = (Q(1, 2),)*n if prototype else self.t
            u = tuple(v+p-w*Q(1, 2) for v, w, p in zip(a, b, t))
            h = u+b if head == B else u
        elif tail == B:
            h = b+apply(self.matrices[4], a) if head == R else a
        elif tail == C:
            z = tuple(apply(m, y[:n] if i % 2 == 0 else y[n:])
                      for i, m in enumerate(self.matrices[:4]))
            h = tuple(i+j-1 for i, j in zip(z[0]+z[2], z[1]+z[3]))
        else:
            h = tuple(v+w*Q(1, 2) for v, w in zip(a, b))+b
        return tuple(1+ALPHA*a for a in h)

    def pose(self, label, y, raised=False, prototype=False):
        n = self.n
        assert len(y) == 2*n and min(y) >= 0 and sum(y) <= 4*n
        slots = []
        for tail, head in ARROWS:
            if tail == label:
                slots.extend(self.payload(tail, head, y, prototype))
            elif head != label:
                slots.extend([0]*(n if head == C else 2*n))
            elif head == A:
                t = (Q(1, 2),)*n if prototype else self.t
                slots.extend([a+b for a, b in zip(y, t)]+list(y[n:]))
            elif head == C:
                slots.extend(y[:n] if tail == A else y[n:])
            else:
                slots.extend(y)
        z = 0
        if label == A:
            z = 1+int(raised)*24*ALPHA
        elif label == R:
            z = 1+ALPHA*sum(p*(x-1) for x, p in zip(y, self.pi))
        slots.append(z)
        private = BASE+Q(sum(y), 2)-sum(slots)
        slots.extend(private if j == label else 0 for j in range(4))
        assert private > 1 and len(slots) == self.d and min(slots) >= 0
        return tuple(slots)

    def template(self):
        points, anchors = [], []
        for label in range(4):
            anchors.append(self.pose(label, self.zero, prototype=True))
            points.append((label, anchors[-1]))
            for j in range(2*self.n):
                y = tuple(4*self.n*int(i == j) for i in range(2*self.n))
                points.append((label, self.pose(label, y, prototype=True)))
        pivots = list(range(8*self.n))+list(range(self.d-3, self.d))
        assert len(pivots)+1 == len(points)
        for L in range(565, 569):
            shape = [tuple(a+L*int(j >= self.d-4 and j != self.d-4+i)
                           for j, a in enumerate(p)) for i, p in points]
            if full_rank([[p[j] for j in pivots]+[1] for p in shape]):
                break
        else:
            raise AssertionError("No usable lifting height")
        q = [Q(sum(col), 4)+Q(3*L, 4)*int(j >= self.d-4)
             for j, col in enumerate(zip(*anchors))]
        for j in range(self.d):
            if j not in pivots:
                v = q.copy()
                v[j] += 1
                shape.append(tuple(v))
        return shape, L

    def shift(self, i, L, raised=False):
        old = self.pose(i, self.zero, prototype=True)
        new = self.pose(i, self.zero, raised)
        return tuple(2+2*L*int(j == self.d-4+i)+b-a
                     for j, (a, b) in enumerate(zip(old, new)))

    def signals(self, seq):
        if not seq or any(i not in range(4) for i in seq):
            raise ValueError("Nonempty route on A,B,C,R required")
        incoming = [0 for _ in seq]
        out = [[] for _ in seq]
        for i, (a, b) in enumerate(zip(seq, seq[1:])):
            if a == b:
                raise ValueError("Repeated adjacent letter")
            start, end = (i, i+1) if (a, b) in ARROWS else (i+1, i)
            out[start].append(end)
            incoming[end] += 1
        ready = [i for i, d in enumerate(incoming) if not d]
        values = [self.zero for _ in seq]
        while ready:
            i = ready.pop()
            for j in out[i]:
                target = self.payload(seq[i], seq[j], values[i])
                if seq[j] == A:
                    target = tuple(v-p for v, p in zip(target, self.t))+target[self.n:]
                elif seq[j] == C:
                    pad = (0,)*self.n
                    target = target+pad if seq[i] == A else pad+target
                values[j] = tuple(map(max, values[j], target))
                incoming[j] -= 1
                if not incoming[j]:
                    ready.append(j)
        return values

    def price(self, seq, L, raised=False):
        total = len(seq)+2
        prev = (0,)*self.d
        for i, y in zip(seq, self.signals(seq)):
            p = self.pose(i, y, raised)
            curr = tuple(a+2+L*(int(j >= self.d-4)+int(j == self.d-4+i))
                         for j, a in enumerate(p))
            total += sum(abs(a-b) for a, b in zip(prev, curr))
            prev = curr
        return total+sum(prev)


def expected(game, word):
    """Read each test backward as complete triples of directed branch types."""
    gap = 0
    for seq in (word, word[::-1]):
        for i, pair in enumerate(zip(seq, seq[1:])):
            if pair != (R, A):
                continue
            digits, j = [], i
            while j >= 0 and seq[j] == R:
                if seq[max(0, j-2):j] == (A, C):
                    digits.append(0)
                    j -= 3
                elif seq[max(0, j-3):j] == (A, B, C):
                    digits.append(1)
                    j -= 4
                elif seq[max(0, j-2):j] == (A, B):
                    digits.append(2)
                    j -= 3
                else:
                    digits = []
                    break
            if not digits:
                continue
            row, block = game.pi, 0
            for digit in digits:
                if block == 0 and digit == 2:
                    block = 1
                else:
                    mat = game.matrices[digit+block*2]
                    row = tuple(sum(a*b for a, b in zip(row, col)) for col in zip(*mat))
                    block = 0
            if block == 0:
                margin = sum(a*b for a, b in zip(row, game.s))
                gap += 2*ALPHA**(i-j)*SCALE*max(margin, 0)
    return gap


def trial(n):
    matrices = [[[Q(int(j == (i+b+1) % n), 2)+Q(1, 2*n) for j in range(n)]
                 for i in range(n)] for b in range(5)]
    return FourGate(matrices, [1]+[0]*(n-1), [0, 1]+[0]*(n-2))


class FourOpeningTests(unittest.TestCase):
    def test_shape(self):
        g = trial(6)
        vertices, L = g.template()
        self.assertEqual((len(vertices), affine_rank(vertices)), (66, 65))
        other = FourGate(g.matrices, g.pi, [1, 0, 0, 0, 0, 0])
        self.assertEqual((vertices, L), other.template())
        for i in range(4):
            a, b = g.shift(i, L), g.shift(i, L, True)
            self.assertEqual(a != other.shift(i, L), i == A)
            self.assertEqual(sum(a), sum(b))
            self.assertEqual(sum(abs(x-y) for x, y in zip(a, b)),
                             48*ALPHA if i == A else 0)
        for raised in (False, True):
            moves = [g.shift(j, L, raised) for j in range(4)]
            for j, col in enumerate(zip(*vertices)):
                shifts = [move[j] for move in moves]
                self.assertGreater(min(col)+min(shifts), 0)
                self.assertLess(max(col)+max(shifts), 4*L)
                if j >= g.d-4:
                    own = shifts.pop(j-(g.d-4))
                    self.assertGreater(min(col)+own-max(col)-max(shifts), Q(4*L, 6))

    def test_all_short_words(self):
        g = trial(2)
        for n in (1, 3, 5):
            for w in product(range(4), repeat=n):
                if all(x != y for x, y in zip(w, w[1:])):
                    self.assertEqual(g.price(w, 565)-g.price(w, 565, True),
                                     expected(g, w), w)

    def test_terminal_signals(self):
        g = trial(6)
        for n in (1, 2, 3):
            for letters in product(range(5), repeat=n):
                w = spell(letters)
                i = len(w)-2 if w[-1] == A else len(w)-3
                self.assertEqual(w[i:i+2], (R, A))
                y = g.signals(w)[i][:g.n]
                target = g.s
                for a in letters[::-1]:
                    target = apply(g.matrices[a], target)
                self.assertEqual(tuple(z-1 for z in y),
                                 tuple(SCALE*ALPHA**i*z for z in target))
                if n <= 2:
                    self.assertEqual(g.price(w, 565)-g.price(w, 565, True), expected(g, w))

    def test_repeated_trip(self):
        g = trial(6)
        shape, L = g.template()
        for count in (1, 2, 5):
            w = spell((0,), count)
            self.assertEqual(g.price(w, L)-g.price(w, L, True), Q(5*count, 805306368))
            path = [(0,)*g.d]
            for i, y in zip(w, g.signals(w)):
                d = len(y)
                vertices = shape[i*(d+1):(i+1)*(d+1)]
                bary = [Q(v, 2*d) for v in y]
                bary = [1-sum(bary)]+bary
                self.assertGreaterEqual(min(bary), 0)
                path.append(tuple(t+sum(a*b for a, b in zip(col, bary))
                                  for t, col in zip(g.shift(i, L), zip(*vertices))))
            path.append(path[0])
            actual = sum(abs(a-b) for p, q in zip(path, path[1:]) for a, b in zip(p, q))
            self.assertEqual(actual+len(w)+2, g.price(w, L))


if __name__ == "__main__":
    unittest.main()
