"""Compare the torus decoder with direct permutation products on every slot."""
from itertools import permutations
import unittest

if __package__:
    from . import power_tape as pt
else:
    import power_tape as pt


def join(p, q):
    return tuple(q[i] for i in p)


def inverse(p):
    out = [None]*len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def repeat(p, n):
    result = tuple(range(len(p)))
    while n:
        if n % 2:
            result = join(result, p)
        n //= 2
        p = join(p, p)
    return result


def probe(x, y, t):
    return join(join(repeat(x, t), repeat(y, t)), repeat(inverse(join(x, y)), t))


def check(test, tape, targets, full=False):
    x, y = tape.rows()
    home = 2*len(targets[0])
    slots = tuple(range(tape.slots))
    for row in (x, y):
        test.assertEqual(tuple(sorted(row)), slots)
    for t, p in zip(tape.addresses, targets):
        block = probe(x, y, t)
        result = join(block, block)
        want = tuple(2*p[i//2]+i%2 for i in range(home)) + slots[home:]
        test.assertEqual(result, want)
        positions = slots if full else range(home)
        for j in positions:
            test.assertEqual(tape.run(t, j, 1), block[j])
            test.assertEqual(tape.run(t, j), want[j])


class TapeTests(unittest.TestCase):
    def test_cycles(self):
        for d in range(1, 8):
            for p in permutations(range(d)):
                a, b = pt._reflections(p)
                for row in (a, b):
                    self.assertEqual(join(row, row), tuple(range(2*d)))
                want = tuple(2*p[i//2]+i%2 for i in range(2*d))
                self.assertEqual(repeat(join(a, b), 2), want)

    def test_symmetric_group(self):
        targets = list(permutations(range(3)))
        tape = pt.compile_tape(targets)
        check(self, tape, targets)
        x, y = tape.rows()
        answers = {p: repeat(probe(x, y, t), 2)
                   for p, t in zip(targets, tape.addresses)}
        for p, perm in answers.items():
            for q, other in answers.items():
                self.assertEqual(join(perm, other), answers[join(p, q)])

    def test_every_slot(self):
        targets = [(1, 0, 2), (0, 2, 1)]
        tape = pt.compile_tape(targets)
        self.assertEqual(tape.slots, 1734)
        check(self, tape, targets, True)
        self.assertTrue(any(tape.run(5, j, 1) != j for j in range(6, tape.slots)))

    def test_all_identity(self):
        targets = [(0,)]*3
        check(self, pt.compile_tape(targets), targets, True)

    def test_validation(self):
        for bad in ([], [()], [(1,)], [(1, 1)], [(0,), (0, 1)], [(True, 0)]):
            with self.assertRaises(ValueError):
                pt.compile_tape(bad)
        tape = pt.compile_tape([(0,)])
        for t, slot in ((-1, 0), (0, -1), (0, tape.slots)):
            with self.assertRaises(ValueError):
                tape.run(t, slot)


if __name__ == "__main__":
    unittest.main()
