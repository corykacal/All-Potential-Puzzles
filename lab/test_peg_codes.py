"""Exact capacities for binary tree peg passes. See peg_codes.md."""
from functools import lru_cache
from itertools import combinations
from unittest import TestCase, main


def pairings(n):
    """All noncrossing perfect matchings in cyclic order."""
    if not n:
        yield ()
        return
    for i in range(1, n, 2):
        for left in pairings(i-1):
            for right in pairings(n-i-1):
                yield (((0, i),) + tuple((u+1, v+1) for u, v in left)
                       + tuple((u+i+1, v+i+1) for u, v in right))


def masks(m):
    """Map each support to one balanced coloring, up to color complement."""
    edges = list(pairings(2*m))
    out = {}
    for ones in combinations(range(1, 2*m), m):
        touch = sum(1 << i for i, matching in enumerate(edges)
                    if all((a in ones) != (b in ones) for a, b in matching))
        out.setdefault(touch, ''.join(str(int(i in ones)) for i in range(2*m)))
    return out


def code(m, allowed=None):
    if m < 1:
        raise ValueError("positive round count required")
    words = masks(m)
    if allowed is not None:
        words = {mask & allowed: tag for mask, tag in words.items() if mask & allowed}
        if not words:
            return ()
    # A strict superset never helps in a disjoint packing.
    valid = [x for x in words if not any(y != x and y & x == y for y in words)]
    conflicts = [sum(1 << j for j, y in enumerate(valid) if x & y)
                 for x in valid]

    @lru_cache(None)
    def best(active):
        if not active:
            return ()
        pivot = min((i for i in range(len(valid)) if active >> i & 1),
                    key=lambda i: (conflicts[i] & active).bit_count())
        use = (pivot,) + best(active & ~conflicts[pivot])
        # With at most one neighbor in the conflict graph we may include
        # pivot by swapping out that neighbor, preserving cardinality.
        if (conflicts[pivot] & active).bit_count() <= 2:
            return use
        skip = best(active ^ (1 << pivot))
        return max(use, skip, key=len)

    indices = best((1 << len(valid))-1)
    return tuple(words[valid[i]] for i in indices)


def project(tags, pegs):
    """Read the signed winding on any subset without expanding the full kit."""
    for t in range(len(tags[0])):
        flip = sum((int(tag[t]) ^ (t % 2)) << j for j, tag in enumerate(tags))
        order = sorted(pegs, key=lambda x: x ^ flip, reverse=bool(t % 2))
        for x in order:
            yield (-1 if t % 2 else 1) * (x+1)


def clears(letters):
    stack = []
    for v in letters:
        if stack and stack[-1] == -v:
            stack.pop()
        else:
            stack.append(v)
    return not stack


class AlternatingOrders(TestCase):
    def test_capacities(self):
        for m, bits in enumerate((1, 2, 3, 8, 15), 1):
            tags = code(m)
            self.assertEqual(len(tags), bits)
            for j in range(bits):
                self.assertTrue(clears(project(tags, (0, 1 << j))))
                for i in range(j):
                    for side in (0, 1 << j):
                        triple = (side, side | (1 << i), side ^ (1 << j))
                        self.assertFalse(clears(project(tags, triple)))

    def test_every_sign_pattern(self):
        for m, bits in enumerate((1, 2, 3, 8, 15), 1):
            options = masks(m)
            sizes = {w: len(code(m, allowed)) for allowed, w in options.items()}
            self.assertEqual(max(sizes.values()), bits)
            self.assertEqual([w for w, n in sizes.items() if n == bits], ["01"*m])

    def test_matching_criterion(self):
        for m in range(1, 6):
            cases = masks(m)
            self.assertNotIn(0, cases)
            for x, a in cases.items():
                for y, b in cases.items():
                    for triple in ((0, 1, 2), (0, 2, 3)):
                        self.assertEqual(clears(project((a, b), triple)), bool(x & y))

    def test_repeat_tag_is_fatal(self):
        tags = code(4)
        repeated = tags + (tags[0],)
        self.assertTrue(clears(project(repeated, (0, 1, 256))))


if __name__ == "__main__":
    main()
