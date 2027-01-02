"""Finite checks for research/words/rope_memory.md. All searches stay in memory."""
from collections import deque
from heapq import heappush, heappop
from math import dist, hypot, inf
import unittest


LETTERS = "aAbB"


def append(word, move):
    if word and word[-1] == move.swapcase():
        return word[:-1]
    return word + move


def run(word):
    if not word:
        return 0
    length = 28
    for x, y in zip(word, word[1:]):
        assert x != y.swapcase()
        length += 24 if x == y else 26 if x.isupper() == y.isupper() else 28
    return length


def words(cap):
    todo = [""]
    while todo:
        w = todo.pop()
        yield w
        for x in LETTERS:
            u = append(w, x)
            if len(u) > len(w) and run(u) <= cap:
                todo.append(u)


def recurrence(cap):
    counts = []
    for t in range(cap-27):
        counts.append(1 + sum(counts[t-cost] for cost in (24, 26, 28) if cost <= t))
    return 1 + (4 * counts[-1] if counts else 0)


def visibility(cap):
    # Vertices are the home and eight corners. Forbid interiors, allow contact.
    corners = [(0, 0)] + [(x, y) for x in (-10, -4, 4, 10) for y in (-3, 3)]

    def clear(p, q):
        # For these vertices, unless horizontal on a top/bottom edge, the
        # interior of every segment lies in -3 < y < 3.
        if p[1] == q[1] and abs(p[1]) == 3:
            return True
        lo, hi = sorted((p[0], q[0]))
        return not any(lo < c+3 and hi > c-3 for c in (-7, 7))

    def cuts(p, q):
        # Upward rays at the two top midpoints. Only y=3 edges can cross.
        if p[1] != 3 or q[1] != 3:
            return ""
        lo, hi = sorted((p[0], q[0]))
        w = "".join(letter for c, letter in ((-7, "A"), (7, "B")) if lo < c < hi)
        return w if p[0] < q[0] else w[::-1].swapcase()

    neighbors = [[(j, dist(p, q), cuts(p, q)) for j, q in enumerate(corners)
                  if p != q and clear(p, q)] for p in corners]
    best = {(0, ""): 0}
    queue = [(0, 0, "")]
    while queue:
        d, i, w = heappop(queue)
        if d > best[i, w]:
            continue
        for j, length, label in neighbors[i]:
            value = d + length
            if value > cap:
                continue
            v = w
            for c in label:
                v = append(v, c)
            if value < best.get((j, v), inf):
                best[j, v] = value
                heappush(queue, (value, j, v))
    return {w: d for (i, w), d in best.items() if i == 0}


def observe(w, x, cap, meter):
    v = append(w, x)
    ok = run(v) <= cap
    new = v if ok else w
    return new, (ok, run(new) if meter else None)


def refinement(cap):
    # Only pass/fail observations. Rejected commands stay put.
    states = list(words(cap))
    transitions = [[observe(w, x, cap, False) for x in LETTERS] for w in states]
    blocks = dict.fromkeys(states, 0)
    while True:
        names = {}
        new = {}
        for w, row in zip(states, transitions):
            signature = tuple((reply, blocks[v]) for v, reply in row)
            new[w] = names.setdefault(signature, len(names))
        if blocks == new:
            return len(names)
        blocks = new


def starts(m):
    p = "b"*m + "A"*(m+2) + "B"
    return tuple(p + s + "aB"*m for s in ("aab", "aba"))


def restore(x, y):
    i = 0
    while i < min(len(x), len(y)) and x[i] == y[i]:
        i += 1
    return len(x) + len(y) - 2*i


def inspect(m, meter):
    # Explore indistinguishable pairs until the first different replies.
    # Thereafter each branch can independently take its shortest return.
    u, v = starts(m)
    cap = 159 + 104*m
    todo = deque([(u, v, 0)])
    seen = {(u, v)}
    first, clean = inf, inf
    while todo:
        p, q, d = todo.popleft()
        if d + 1 >= clean or d + max(restore(u, p), restore(v, q)) >= clean:
            continue
        for letter in LETTERS:
            a, ra = observe(p, letter, cap, meter)
            b, rb = observe(q, letter, cap, meter)
            if ra != rb:
                first = min(first, d+1)
                clean = min(clean, d+1 + max(restore(u, a), restore(v, b)))
            elif (a, b) not in seen:
                seen.add((a, b))
                todo.append((a, b, d+1))
    return first, clean


class RopeMemoryTest(unittest.TestCase):
    def test_corner_geometry(self):
        oracle = visibility(120)
        self.assertEqual(len(oracle), 161)
        self.assertEqual(oracle, {w: run(w) for w in words(120)})

    def test_count(self):
        for cap in (0, 27, 28, 52, 54, 56, 159, 263):
            self.assertEqual(recurrence(cap), sum(1 for _ in words(cap)))
        self.assertEqual([recurrence(cap) for cap in (159, 263, 367)],
                         [1073, 85009, 6803233])

    def test_minimal_binary_states(self):
        for cap in (0, 28, 52, 54, 56, 100, 159):
            self.assertEqual(refinement(cap), recurrence(cap))

    def test_connector_prices(self):
        keys = sorted(words(120), key=len)
        for phase in range(4):
            price = {w: (7*i + phase) % 41 if (i+phase) % 3 else inf
                     for i, w in enumerate(keys)}
            best = price.copy()
            for w in reversed(keys[1:]):
                best[w[:-1]] = min(best[w[:-1]], 1 + best[w])
            for w in keys[1:]:
                best[w] = min(best[w], 1 + best[w[:-1]])
            for p in keys:
                self.assertEqual(best[p], min(price[q] + restore(p, q) for q in keys))

    def test_demonstration(self):
        first, second = starts(1)
        self.assertEqual((first, second), ("bAAABaabaB", "bAAABabaaB"))
        self.assertEqual(sorted(first), sorted(second))
        attempted = []
        for w in (first, second):
            values = [run(w)]
            for c in "bAbA":
                w = append(w, c)
                values.append(run(w))
            attempted.append(values)
        self.assertEqual(attempted, [[262, 234, 208, 232, 260], [262, 234, 210, 236, 264]])
        self.assertAlmostEqual(hypot(120, 526), 539.51, places=2)

    def test_optimal_interrogation(self):
        for m in range(1, 4):
            self.assertEqual(inspect(m, False), (4*m, 8*m))
            self.assertEqual(inspect(m, True), (2*m, 4*m))


if __name__ == "__main__":
    unittest.main()
