"""Three Landings. Corner geometry and shortest-script checks."""
import unittest
from collections import Counter
from fractions import Fraction
from itertools import product

if __package__:
    from . import hand_motion as game
else:
    import hand_motion as game


BRICK = (1, 2, 3)
WIN = "NWNESSENWWWNESSE"


def corners(sides, trial):
    """All eight labeled vertices in doubled world coordinates."""
    a, b, c = sides[trial:]+sides[:trial]
    return tuple(product((-a, a), (-b, b), (0, 2*c)))


def roll(vertices, letter):
    """Rotate about the actual supporting edge, independently of center updates."""
    j = int(letter in "NS")
    sign = 1 if letter in "EN" else -1
    pivot = sign*max(sign*v[j] for v in vertices)
    moved = []
    for v in vertices:
        w = list(v)
        w[j] = pivot+sign*v[2]
        w[2] = sign*(pivot-v[j])
        moved.append(tuple(w))
    return tuple(moved)


def verify_corners(test, sides, word, t, u):
    start = tuple(corners(sides, i) for i in range(3))
    boxes = start
    for i, ((frame, xy), width) in enumerate(game.positions(sides, word)):
        if i:
            boxes = tuple(roll(v, word[i-1]) for v in boxes)
        ends = tuple(sum(v[k] for v in box)//8 for box in boxes for k in (0, 1))
        test.assertEqual(ends, xy)
        test.assertEqual(max(abs(v[j]) for box in boxes for v in box for j in (0, 1)), width)
        for box in boxes:
            test.assertEqual(min(v[2] for v in box), 0)
    test.assertEqual(frame, (1, 2, 3))
    shifts = game.target(sides, t, u)
    for i, (initial, final) in enumerate(zip(start, boxes)):
        dx, dy = shifts[2*i:2*i+2]
        test.assertEqual(final, tuple((x+dx, y+dy, z) for x, y, z in initial))


def shortest_diagonals():
    """Enumerate only the 16-tip candidate tours from the prescribed edge loads."""
    left = [2, 4, 2, 2, 4, 2]

    def visit(v, prefix):
        if len(prefix) == 16:
            if not v:
                yield prefix
            return
        for e in (v, (v-1) % 6):
            if left[e]:
                left[e] -= 1
                yield from visit((2*e+1-v) % 6, prefix+"ESENWN"[e])
                left[e] += 1

    yield from visit(0, "")


def extents(sides, word):
    """Signed edge coordinates at every landing."""
    for trial in range(3):
        vertices = corners(sides, trial)
        for letter in " "+word:
            if letter != " ":
                vertices = roll(vertices, letter)
            for j in (0, 1):
                yield max(v[j] for v in vertices)
                yield -min(v[j] for v in vertices)


def coefficients(word):
    """Recover all affine forms in a,d from their values at (1,1) and (2,1)."""
    return {(y-x, 2*x-y) for x, y in zip(extents(BRICK, word), extents((2, 3, 4), word))}


class ThreeLandings(unittest.TestCase):
    def test_mat_sizes(self):
        expected = {9: None, 10: None, 11: (20, 8), 12: (20, 10),
                    13: (18, 12), 14: (16, 1), 15: (16, 5), 16: (16, 13)}
        for cap, answer in expected.items():
            result = game.mat_solution(BRICK, cap)
            if answer is None:
                self.assertIsNone(result)
                continue
            self.assertEqual((len(result.word), result.count), answer)
            self.assertLessEqual(game.minimum_mat(BRICK, result.word), cap)
            verify_corners(self, BRICK, result.word, 1, 1)
        self.assertEqual(game.mat_solution(BRICK, Fraction(29, 2)), (WIN, 1))

    def test_arithmetic_progression_certificate(self):
        scripts = set(shortest_diagonals())
        self.assertEqual(len(scripts), 48)
        self.assertIn(WIN, scripts)
        forms = coefficients(WIN)
        self.assertIn((5, 9), forms)
        self.assertTrue(all(a <= 5 and d <= 9 for a, d in forms))
        second = 0
        for w in scripts-{WIN}:
            forms = coefficients(w)
            self.assertTrue(any(a >= 5 and d >= 10 for a, d in forms))
            if (5, 10) in forms and all(a <= 5 and d <= 10 for a, d in forms):
                second += 1
            else:
                self.assertTrue(any(a >= 5 and d >= 10 and a+d > 15 for a, d in forms))
        self.assertEqual(second, 4)

    def test_meet_in_middle(self):
        # Count all scripts up to length 16 using two independent half walks.
        # The backward half is a forward walk translated by the desired shift.
        goal = (6, 6, -6, -6, 0, 0)
        paths = Counter({game.HOME: 1})
        for depth in range(9):
            count = sum(m*paths[frame, tuple(a-b for a, b in zip(xy, goal))]
                        for (frame, xy), m in paths.items())
            self.assertEqual(count, 48 if depth == 8 else 0)
            if depth == 8:
                break
            more = Counter()
            for (frame, xy), multiplicity in paths.items():
                for _, new, delta, _ in game.commands(BRICK, frame):
                    more[new, tuple(a+b for a, b in zip(xy, delta))] += multiplicity
            paths = more

    def test_open_plane(self):
        for sides in (BRICK, (2, 4, 6), (1, 2, 4), (4, 8, 9), (2, 5, 7)):
            r, s, _ = game.geometry(sides)
            for t, u in ((0, 0), (1, 1), (1, -1), (2, 0), (0, -2), (-1, 3)):
                answer = game.open_solution(sides, t, u)
                expected = 4*(r+s)*(abs(t)+abs(u))+4*int(bool(t) != bool(u))
                self.assertEqual(len(answer.word), expected)
                self.assertGreater(answer.count, 0)
                verify_corners(self, sides, answer.word, t, u)
        self.assertEqual(game.open_solution(BRICK).count, 48)
        self.assertEqual(game.open_solution(BRICK, 2, 0).count, 88)

    def test_marks(self):
        self.assertIsNone(game.open_solution(BRICK, 1, 0))
        unmarked = game.open_solution(BRICK, 1, 0, False)
        self.assertEqual((len(unmarked.word), unmarked.count), (12, 28))
        self.assertEqual(list(game.positions(BRICK, unmarked.word))[-1][0],
                         ((-1, -2, 3), (6, 0, -6, 0, 0, 0)))
        self.assertIsNone(game.mat_solution(BRICK, 11, 1, 0))

    def test_two_involutions(self):
        for sides in (BRICK, (3, 5, 9)):
            for v in (0, 1):
                for letters in ("EW", "SN"):
                    seq = letters[v]+letters[1-v]
                    self.assertEqual(list(game.positions(sides, seq))[-1][0], game.HOME)
            for copies in (1, 2, 5):
                for word, direction in (("EN", 1), ("SW", -1)):
                    pose = list(game.positions(sides, word*(3*copies)))[-1][0]
                    self.assertEqual(pose, (game.HOME[0], (2*direction*copies*sum(sides),)*6))

    def test_invalid_inputs(self):
        for sides in ((1, 1, 2), (2, 1, 3), (0, 2, 3)):
            with self.assertRaises(ValueError):
                game.open_solution(sides)
        with self.assertRaises(ValueError):
            game.minimum_mat(BRICK, "ESZ")


if __name__ == "__main__":
    unittest.main()
