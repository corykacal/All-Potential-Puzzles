"""Run with `py -3 -B lab/test_one_key_small.py`. Takes a few seconds and needs only Python."""
import itertools
import unittest
from collections import deque

import one_key_small as o


def classes(n):
    """One rule from each class under renaming plates and swapping in and out."""
    places = o.settings(n)
    index = {x: k for k, x in enumerate(places)}
    maps = [[index[tuple(x[p[i]] ^ z[i] for i in range(n))] for x in places]
            for p in itertools.permutations(range(n)) for z in places]
    seen = bytearray(1 << len(places))
    for mask in range(1, 1 << len(places)):
        if not seen[mask]:
            bits = [k for k in range(len(places)) if mask >> k & 1]
            for m in maps:
                seen[sum(1 << m[k] for k in bits)] = 1
            yield {places[k] for k in bits}


def play(axes, strokes, table):
    """Plays the table itself, without `faults`. All moves of one cell are tried: the key
    alone, and every group of plates with one common direction, with and without the key.
    Returns the fewest plate moves between any two arrangements."""
    n = len(axes)
    fits = lambda h, x: h in table and all(c == "F" or c == "OI"[b] for c, b in zip(table[h], x))
    spots = [(x, h) for h in table for x in o.settings(n) if fits(h, x)]
    after = {}
    for x, h in spots:
        out = []
        for u in o.UNITS:
            g = o.plus(h, u)
            can = [i for i in range(n) if tuple((1 - 2 * x[i]) * c for c in o.push(axes, strokes, i)) == u]
            for size in range(len(can) + 1):
                for group in itertools.combinations(can, size):
                    y = tuple(1 - b if i in group else b for i, b in enumerate(x))
                    out += [(size, (y, k)) for k in (h, g) if fits(k, y)]
        after[x, h] = out
    far = {}
    for start in spots:
        best, todo = {start: 0}, deque([start])
        while todo:
            s = todo.popleft()
            for cost, t in after[s]:
                if best[s] + cost < best.get(t, 99):
                    best[t] = best[s] + cost
                    (todo.append if cost else todo.appendleft)(t)
        far[start] = best
    return far


def distances(rule):
    far = {}
    for x in rule:
        best, todo = {x: 0}, deque([x])
        while todo:
            z = todo.popleft()
            for i in range(len(z)):
                y = o.flip(z, i)
                if y in rule and y not in best:
                    best[y] = best[z] + 1
                    todo.append(y)
        far[x] = best
    return far


class OneKeySmall(unittest.TestCase):
    def agree(self, rule, axes, strokes, table):
        """Positions, and the number of plate moves between any two of them."""
        far, want = play(axes, strokes, table), distances(rule)
        self.assertEqual({x for x, _ in far}, set(rule))
        for (x, h), best in far.items():
            got = {}
            for (y, g), cost in best.items():
                got.setdefault(y, set()).add(cost)
            self.assertEqual(got, {y: {c} for y, c in want[x].items()})
            self.assertTrue(all(s in best for s in far if s[0] in want[x]))

    def test_saved_machines(self):
        for rule, axes, strokes, table in o.SMALL.values():
            r = rule(len(axes))
            self.assertEqual(o.faults(r, axes, strokes, table), [])
            self.agree(r, axes, strokes, table)

    def test_every_rule_on_four_plates(self):
        count = 0
        for rule in classes(4):
            count += 1
            machine = o.flat(rule)
            self.assertEqual(o.faults(rule, *machine), [])
            self.agree(rule, *machine)
        self.assertEqual(count, 401)

    def test_every_rule_on_three_plates(self):
        # Three plates are four plates of which the last one always stays pulled out.
        for mask in range(1, 256):
            rule = {x + (0,) for k, x in enumerate(o.settings(3)) if mask >> k & 1}
            self.assertEqual(o.faults(rule, *o.flat(rule)), [])

    def test_a_wrong_letter_is_found(self):
        for rule, axes, strokes, table in o.SMALL.values():
            r = rule(len(axes))
            for h in table:
                for i, letter in itertools.product(range(len(axes)), "OIF"):
                    if letter != table[h][i]:
                        word = table[h][:i] + letter + table[h][i + 1:]
                        self.assertTrue(o.faults(r, axes, strokes, {**table, h: word}))
                self.assertTrue(o.faults(r, axes, strokes,
                                         {k: w for k, w in table.items() if k != h}))


if __name__ == "__main__":
    unittest.main()
