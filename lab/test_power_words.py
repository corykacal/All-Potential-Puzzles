"""Test the compiled equality conditions against direct free-word calculations."""
from itertools import product
import unittest

if __package__:
    from . import power_words as pw
else:
    import power_words as pw


def clean(w):
    while True:
        for i in range(1, len(w)):
            if w[i-1] == -w[i]:
                w = w[:i-1]+w[i+1:]
                break
        else:
            return w


def conjugate(words, path):
    return tuple(clean(tuple(-x for x in path[::-1])+w+path) for w in words)


def swap(words):
    return tuple(tuple((3-x if x > 0 else -3-x) for x in w) for w in words)


def direct(start):
    """Explore every common change of base that keeps both words length <= 2."""
    todo, seen = [start], {start}
    while todo:
        current = todo.pop()
        for x in (-2, -1, 1, 2):
            nxt = conjugate(current, (x,))
            if nxt not in seen and max(map(len, nxt)) <= 2:
                todo.append(nxt)
                seen.add(nxt)
    return seen


class WordTests(unittest.TestCase):
    def test_small(self):
        words = [w for n in range(3) for w in product((-2, -1, 1, 2), repeat=n)
                 if w == clean(w)]
        self.assertEqual(len(words), 17)
        rows = list(product(words, repeat=2))
        for left in rows:
            exact = direct(left)
            renamed = exact | {swap(x) for x in exact}
            for right in rows:
                options = list(pw.alternatives(left, right))
                self.assertEqual(() in options, right in exact, (left, right))
                self.assertEqual(bool(options), right in renamed, (left, right))

    def test_ambiguity(self):
        for k in range(1, 11):
            a = tuple(range(1, k+1))
            b = tuple(range(k+1, 2*k+1))
            choices = list(pw.alternatives([a], [b]))
            self.assertEqual(len(choices), k)
            self.assertEqual(len({frozenset(c) for c in choices}), k)

    def test_individual_only(self):
        a = [(1,), (2,), (1, 2)]
        b = [(1,), (2,), (2, 1)]
        self.assertFalse(pw.possible(a, b, lambda x: 0))
        self.assertTrue(all(pw.possible([x], [y], int) for x, y in zip(a, b)))

    def test_renamed(self):
        for n in (1, 2, 7, 50):
            rows = [(1,)*n+(2,), (1,)*(n+1)+(2,), (2,)]
            dst = swap(conjugate(rows, (1,)*n+(2, -1)*n))
            self.assertEqual(len(list(pw.alternatives(rows, dst))), 1)
            self.assertTrue(pw.possible(rows, dst, lambda x: 0))
            self.assertFalse(pw.possible(rows, dst, int))

    def test_empty_and_bad(self):
        self.assertTrue(pw.possible([(), (1, -1)], [(), ()], int))
        self.assertFalse(pw.possible([()], [], int))
        self.assertFalse(pw.possible([(1,)], [(-1,)], int))
        with self.assertRaises(ValueError):
            pw.possible([(0,)], [()], int)


if __name__ == "__main__":
    unittest.main()
