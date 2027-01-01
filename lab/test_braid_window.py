"""Test all-generator windows of the Vernitski family, see braid_window.md."""
from functools import lru_cache
from itertools import product
import unittest


def inverse(word):
    return tuple(-x for x in reversed(word))


def power(letter, n):
    return (letter if n > 0 else -letter,)*abs(n)


def block(e, n):
    return (e, -3*e) + power(2, n) + (3*e, -e)


def hard(e, p, q):
    return power(2, -p) + block(e, q) + power(2, p) + block(e, -q)


def crossings(word):
    labels = list(range(4))
    counts = {}
    for z in word:
        i = abs(z)-1
        key = tuple(sorted(labels[i:i+2]))
        counts[key] = counts.get(key, 0) + (1 if z > 0 else -1)
        labels[i], labels[i+1] = labels[i+1], labels[i]
    return counts


@lru_cache(None)
def possible(word):
    counts = crossings(word)
    assert sum(map(abs, counts.values())) == len(word)

    def visit(order, prefix):
        if len(prefix) == len(word):
            yield prefix
            return
        for i in range(3):
            key = tuple(sorted(order[i:i+2]))
            count = counts.get(key, 0)
            if count:
                sign = 1 if count > 0 else -1
                counts[key] -= sign
                moved = order[:i] + order[i:i+2][::-1] + order[i+2:]
                yield from visit(moved, prefix + (sign*(i+1),))
                counts[key] += sign

    return frozenset(visit(tuple(range(4)), ()))


def reduce_free(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == -letter:
            stack.pop()
        else:
            stack.append(letter)
    return tuple(stack)


@lru_cache(None)
def action(word):
    # Artin action on the four free generators.
    g = [(i,) for i in range(1, 5)]
    for z in word:
        i = abs(z)-1
        x, y = g[i:i+2]
        if z > 0:
            g[i:i+2] = reduce_free(x+y+inverse(x)), x
        else:
            g[i:i+2] = y, reduce_free(inverse(y)+x+y)
    return tuple(g)


def slide(e, h, b):
    # Move b to the right through the block of exponent h.
    s = b//2
    a, c = (s, 3*s) if e == s else (3*s, s)
    core = power(2, h)
    other = power(abs(c), h)
    yield (b,) + block(e, h)
    if e != s:
        yield (b, a, -c) + core + (3*e, -e)
        yield (b, a, -c) + core + (c, -a)
    yield (b, a, b) + other + (-b, -a)
    for j in range(len(other)+1):
        yield (a, b) + other[:j] + (a,) + other[j:] + (-b, -a)
    yield (a, b) + other + (-b, -a, b)
    yield (a, -c) + core + (c, -a, b)
    if e != s:
        yield (e, -3*e) + core + (c, -a, b)
        yield block(e, h) + (b,)


def untangle(e, p, q):
    w = hard(e, p, q)
    yield w
    if abs(q) <= abs(p):
        strip = list(slide(e, q, power(2, p)[0]))[::-1]
        for j in range(abs(p), 0, -1):
            assert w[j:j+len(strip[0])] == strip[0]
            for step in strip[1:]:
                w = w[:j]+step+w[j+len(step):]
                yield w
            assert w[j-1] == -w[j]
            w = w[:j-1]+w[j+1:]
            yield w
    else:
        start = abs(p)+2+abs(q)
        for i in (start, start+2+abs(p)):
            w = w[:i]+w[i:i+2][::-1]+w[i+2:]
            yield w
        strip = list(slide(-e, p, power(2, q)[0]))
        for j in range(start-1, start-1-abs(q), -1):
            assert w[j:j+len(strip[0])] == strip[0]
            for step in strip[1:]:
                w = w[:j]+step+w[j+len(step):]
                yield w
        for i in (abs(p)+2, 2*abs(p)+4):
            w = w[:i]+w[i:i+2][::-1]+w[i+2:]
            yield w
    while w:
        i = next(j for j in range(len(w)-1) if w[j] == -w[j+1])
        w = w[:i]+w[i+2:]
        yield w


class WindowTest(unittest.TestCase):
    def test_short_factors(self):
        for r, s, a, c in product(range(-6, 7), range(-6, 7), (1, -1), (3, -3)):
            for middle in ((a, c), (c, a)):
                w = power(2, r)+middle+power(2, s)
                for i in range(len(w)):
                    for j in range(i+1, len(w)+1):
                        part = w[i:j]
                        variants = {part}
                        for k in range(len(part)-1):
                            if abs(abs(part[k])-abs(part[k+1])) == 2:
                                variants.add(part[:k]+part[k:k+2][::-1]+part[k+2:])
                        self.assertEqual(possible(part), variants)

    def test_sharp_construction(self):
        sizes = (-6, -5, -4, -3, -2, 2, 3, 4, 5, 6)
        for e, p, q in product((1, -1), sizes, sizes):
            script = iter(untangle(e, p, q))
            prev = next(script)
            widest = 0
            for curr in script:
                left, right = prev, curr
                while left and right and left[0] == right[0]:
                    left, right = left[1:], right[1:]
                while left and right and left[-1] == right[-1]:
                    left, right = left[:-1], right[:-1]
                self.assertLessEqual(len(right), len(left))
                self.assertEqual(action(left), action(right))
                widest = max(widest, len(left))
                prev = curr
            self.assertEqual(prev, ())
            self.assertEqual(widest, min(abs(p), abs(q))+2)


if __name__ == '__main__':
    unittest.main()
