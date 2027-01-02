"""Labelled crossing replay for research/words/band_loops.md."""
from collections import Counter
from itertools import product
import unittest


def cross(a, b, over=True):
    return [(x, y) if over else (y, x) for y in b for x in reversed(a)]


def clasp(a, b):
    first = cross(a, b)
    return first + [(y, x) for x, y in reversed(first)]


def endpoint(order, word):
    current = list(order)
    for u, v in word:
        i, j = current.index(u), current.index(v)
        assert abs(i - j) == 1
        current[i], current[j] = current[j], current[i]
    return current


class Replay:
    def __init__(self, order, word, width):
        self.order = order
        self.word = word[:]
        self.width = width
        self.base = self.peak = len(word)
        self.count = Counter()
        assert endpoint(order, word) == order

    def change(self, i, before, after, tag):
        # Crossing (u,v) means u above v. Inverting reverses the list.
        assert self.word[i:i + len(before)] == before
        if tag == "swap":
            assert len(before) == 2 and len(set(sum(before, ()))) == 4
            assert before[::-1] == after
        elif tag == "triangle":
            assert len(before) == 3 and before[::-1] == after
            assert len({frozenset(x) for x in before}) == 3
            assert len(set(sum(before, ()))) == 3
            assert len({u for u, _ in before}) == 2
        elif tag == "insert":
            assert not before and len(after) == 2 and after[0] == after[1]
            endpoint(endpoint(self.order, self.word[:i]), after)
        elif tag == "delete":
            assert not after and len(before) == 2 and before[0] == before[1]
        else:
            x = tag
            labels = set(sum(before + after, ()))
            start = endpoint(self.order, self.word[:i])
            slots = [start.index(u) for u in labels]
            assert max(slots) - min(slots) + 1 <= self.width
            assert len(after) <= len(before)
            assert endpoint(start, before) == endpoint(start, after)
            assert all(v != x for _, v in before + after)
            assert [e for e in before if e[0] != x] == [e for e in after if e[0] != x]
            tag = "slide"
        self.word[i:i + len(before)] = after
        self.peak = max(self.peak, len(self.word))
        self.count[tag] += 1

    def arrange(self, p, target):
        for k, edge in enumerate(target, p):
            j = self.word.index(edge, k, p + len(target))
            while j > k:
                pair = self.word[j-1:j+1]
                self.change(j-1, pair, pair[::-1], "swap")
                j -= 1

    def erase(self, p, word):
        assert self.word[p:p + 2*len(word)] == word + word[::-1]
        for i in reversed(range(p, p + len(word))):
            self.change(i, self.word[i:i+2], [], "delete")

    def through(self, p, base, travel):
        # Move a single cord's pass left over every crossing of base.
        assert self.word[p:p + len(base) + len(travel)] == base + travel
        for i in reversed(range(p, p + len(base))):
            j = i
            while set(self.word[j]).isdisjoint(self.word[j+1]):
                pair = self.word[j:j+2]
                self.change(j, pair, pair[::-1], "swap")
                j += 1
            tri = self.word[j:j+3]
            self.change(j, tri, tri[::-1], "triangle")
            for k in range(j + 2, i + len(travel)):
                pair = self.word[k:k+2]
                self.change(k, pair, pair[::-1], "swap")
        assert self.word[p:p + len(base) + len(travel)] == travel + base

    def switch(self, p, x, a, b):
        left = cross(a, [x], False)
        right = cross([x], b)
        body = clasp(a, b)
        old = left + body + left[::-1]
        new = right + body + right[::-1]
        assert self.word[p:p+len(old)] == old
        if not b:
            self.erase(p, left)
        elif len(a) + len(b) + 1 <= self.width:
            self.change(p, old, new, x)
        else:
            y, rest = b[0], b[1:]
            c = cross(a, [y])
            d = cross(a, [y], False)[::-1]
            inner = clasp(a, rest)
            end = p + len(left) + len(c)
            edge = (x, y)
            self.change(end, [], [edge, edge], "insert")
            self.arrange(end, [edge] + inner + [edge])
            for start, row, mirror in (
                    (p, c, False), (end + 1 + len(inner), d[::-1], True)):
                def orient(w):
                    return w[::-1] if mirror else w
                interleaved = [e for pair in zip(left, row) for e in pair]
                self.arrange(start, orient(interleaved + [edge]))
                for i in reversed(range(len(a))):
                    idx = start + (2*(len(a)-1-i) if mirror else 2*i)
                    tri = self.word[idx:idx+3]
                    self.change(idx, tri, tri[::-1], "triangle")
                self.arrange(start, orient([edge] + row + left))
            self.switch(p + 1 + len(c), x, a, rest)
            self.arrange(p, new)
        assert self.word[p:p+len(new)] == new


def puzzle(m):
    a, p, q, b = [list(range(i*m, (i+1)*m)) for i in range(4)]
    k, t = clasp(p, q), clasp(a, b)
    e, f = cross(a, p, False), cross(q, b)
    h = e + f + t + f[::-1] + e[::-1]
    return (a, p, q, b), k + h + k[::-1] + h[::-1]


def solve(m, width):
    (a, p, q, b), initial = puzzle(m)
    run = Replay(a+p+q+b, initial, width)
    k, t = clasp(p, q), clasp(a, b)
    e, f = cross(a, p, False), cross(q, b)
    outer = cross(p, b)
    full = cross(p+q, b)
    for j in reversed(range(m)):
        before = cross(a, p[:j], False) + cross(p[j+1:]+q, b)
        leg = cross(a, [p[j]], False)
        run.arrange(len(k), before + leg + t + leg[::-1] + before[::-1])
        run.switch(len(k) + len(before), p[j], a, b)
    run.arrange(len(k), full + t + full[::-1])
    for j, y in enumerate(b):
        run.through(2*m*j, k, cross(p+q, [y]))
    run.arrange(len(full), t + k)
    for j, y in enumerate(reversed(b)):
        run.through(len(full) + len(t) + 2*m*j, k, cross(p+q, [y])[::-1])
    run.erase(2*len(full) + len(t), k)
    run.arrange(len(full) + len(t), outer[::-1] + f[::-1] + f + e)
    run.erase(len(full) + len(t) + len(outer), f[::-1])
    sweep = cross(a+b, p, False)
    run.arrange(len(full) + len(t), sweep)
    for j, x in enumerate(p):
        run.through(len(full) + 2*m*j, t, cross(a+b, [x], False))
    run.erase(len(full) + len(sweep), t)
    run.arrange(0, f + outer + outer[::-1] + e)
    run.erase(len(f), outer)
    run.arrange(0, e + f)
    run.erase(0, e + f)
    assert not run.word
    return run


class BandTests(unittest.TestCase):
    def test_replay(self):
        # 0 disables all wide slides, giving elementary moves only.
        for m in range(1, 7):
            for k in [0, *range(3, 2*m+2)]:
                with self.subTest(m=m, width=k):
                    r = solve(m, k)
                    split = min(m, 2*m+1-k)
                    self.assertEqual(r.base, 16*m*m)
                    self.assertEqual(r.peak-r.base, 2*split)
                    self.assertEqual(r.count["insert"], m*split)
                    self.assertEqual(r.count["triangle"], 6*m**3 + 2*m*m*split)
                    self.assertEqual(r.count["slide"], m if split < m else 0)

    def test_transversals(self):
        small = puzzle(1)[1]
        for m in range(1, 6):
            blocks, word = puzzle(m)
            for t in product(*blocks):
                restricted = [(t.index(u), t.index(v)) for u, v in word if u in t and v in t]
                self.assertEqual(restricted, small)

    def test_missing_strand_budget(self):
        a, b = [0, 1], [3, 4]
        e = cross(a, [2], False)
        f = cross([2], b)
        t = clasp(a, b)
        old = e + t + e[::-1]
        r = Replay(list(range(5)), old, 4)
        with self.assertRaises(AssertionError):
            r.change(0, old, f + t + f[::-1], 2)


if __name__ == "__main__":
    unittest.main()
