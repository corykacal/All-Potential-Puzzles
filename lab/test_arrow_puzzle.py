"""Finite checks for simultaneous comparison failures in arrow_puzzle.md."""
from itertools import combinations, permutations, product
import unittest

if __package__:
    from .diagram_cost import diagram, extend, minimum
else:
    from diagram_cost import diagram, extend, minimum


def image(table, x, mode):
    """Label zero is the common star. Vector modes use bit masks."""
    if mode == "sets":
        return table[x]
    skip = int(mode == "reduced")
    out = 0
    for j in range(skip, len(table)):
        if x & (1 << (j-skip)) and table[j] >= skip:
            out ^= 1 << (table[j]-skip)
    return out


def elements(size, mode):
    return range(size if mode == "sets" else 2**(size-int(mode == "reduced")))


def network(types, r):
    """Rows =, x, ! are aligned, exchanged, shifted. O and B are open and blocked."""
    ranks, arrows = {}, {}
    right = {"=": (0, 1, 2), "x": (0, 2, 1), "!": (0, 3, 2),
             "O": (0, 1, 2, 3), "B": (0, 3, 2, 1)}
    for i, kind in enumerate(types):
        left = tuple(range(len(right[kind])))
        ranks["A", i] = ranks["L", i] = ranks["R", i] = 2
        for j in range(r):
            ranks["U", i, j] = len(left) if j in (0, r-1) else 4
        for j in range(r-1):
            v = "V", i, j
            ranks[v] = 4
            arrows[("U", i, j), v] = left if j == 0 else tuple(range(4))
            arrows[("U", i, j+1), v] = right[kind] if j == r-2 else tuple(range(4))
        arrows[("U", i, 0), ("L", i)] = (0, 1, 1, 0) if kind in "OB" else (0, 1, 0)
        arrows[("U", i, r-1), ("R", i)] = (0, 1, 0, 0) if kind in "OB" else (0, 1, 0)
    for i in range(len(types)):
        for dst in ranks:
            if dst[0] == "A":
                continue
            if i != dst[1]:
                arrows[("A", i), dst] = (0, 0)
            elif dst[0] in ("L", "R"):
                arrows[("A", i), dst] = (0, 1)
    return ranks, arrows


def substitute(mapping, word):
    """Free group words use signed one-based indices. Tables list positive images."""
    stack = []
    for x in word:
        letters = mapping[abs(x)-1]
        for y in letters if x > 0 else (-z for z in reversed(letters)):
            if stack and stack[-1] == -y:
                stack.pop()
            else:
                stack.append(y)
    return tuple(stack)


def twin_words(v, size, r, inverse=False):
    """Convert the row at index zero, including the right-end palette change."""
    if v[1] != 0 or v[0] not in ("U", "V"):
        return tuple((j+1,) for j in range(size))
    forward = ((1,), (2, -1, 4), (3,), (2, -3, 1))
    backward = ((1,), (4, -1, 3), (3,), (1, -3, 1, -4, 2))
    if v != ("U", 0, r-1):
        return backward if inverse else forward
    swap = ((1,), (4,), (3,), (2,))
    first, last = (swap, backward) if inverse else (forward, swap)
    return tuple(substitute(last, word) for word in first)


def can_link(ranks, arrows, i, r, linked, mode):
    """Propagate possible images of + through a chosen subset of the U arrows."""
    goal = 2 if mode == "free" else 1
    previous = None
    for j in range(r):
        if not (linked >> j & 1):
            previous = None
            continue
        u = "U", i, j
        values = set(elements(ranks[u], mode))
        if j in (0, r-1):
            end = ("L" if j == 0 else "R", i)
            values = {x for x in values if image(arrows[u, end], x, mode) == goal}
        if previous is not None:
            values = {x for x in values if image(arrows[u, ("V", i, j-1)], x, mode) in previous}
        if not values:
            return False
        if j < r-1:
            previous = {image(arrows[u, ("V", i, j)], x, mode) for x in values}
    return True


def axes(n, r, special):
    """Opposite fence orders on axes zero and one, with a single delayed bottom per axis."""
    first = [*special, *(i for i in range(n) if i not in special)]
    if len(special) > 1:
        first.append(first.pop(1))
    for t in range(max(2, len(special))):
        groups = first[::-1] if t == 1 else first[:]
        if t < len(special):
            groups.remove(special[t])
            groups.insert(0, special[t])
        order = [("A", i) for i in reversed(groups)]
        for i in groups:
            fence = [("U", i, 0), ("L", i)]
            for j in range(1, r):
                fence.extend([("U", i, j), ("V", i, j-1)])
            fence.append(("R", i))
            if t == 1:
                def mirror(x):
                    if x[0] in ("L", "R"):
                        return ("R" if x[0] == "L" else "L", i)
                    return (x[0], i, r-(1 if x[0] == "U" else 2)-x[2])
                fence = list(map(mirror, fence))
            if t < len(special) and i == special[t]:
                order[-1:] = [fence.pop(0), order[-1]]
            order.extend(fence)
        yield order


class ArrowPuzzle(unittest.TestCase):
    def test_control_count_solver(self):
        for kind in ("set", "pointed", "binary"):
            pair = diagram(kind, (1, 2), {})
            for arrow in ((0, 1), (1, 0)):
                self.assertIsNotNone(extend(pair, set(pair.maps) | {arrow}))
            self.assertEqual(minimum(pair).count, 1)
            maps = {(0, 1): (0, 1, 2), (1, 2): (0, 0, 0, 1), (0, 3): (0, 1, 0)}
            if kind == "binary":
                maps = {k: tuple(1 << i for i in v) for k, v in maps.items()}
            four = diagram(kind, (3, 4, 2, 2), maps)
            self.assertEqual(minimum(four).count, 2)

    def test_three_fixed_positions(self):
        # Identity factors through a two-element stage but not a singleton.
        def possible(k):
            before = list(product(range(k), repeat=2))
            after = list(product(range(2), repeat=k))
            self.assertTrue(before and after)
            return any(tuple(g[v] for v in f) == (0, 1) for f in before for g in after)
        self.assertFalse(possible(1))
        self.assertTrue(possible(2))

    def test_four_settings(self):
        # A=(*,u,v), B adds w, D=(*,u), C=(*,w).
        for mode in ("sets", "free", "reduced"):
            skip = int(mode == "reduced")
            # Represent a linear map by its images on basis elements.
            def tables(a, b):
                for tail in product(elements(b, mode), repeat=a-skip):
                    yield (0,)*skip+tail

            def known(f):
                if mode == "sets":
                    return f
                return tuple(0 if x < skip else 1 << (x-skip) for x in f)

            def apply(f, x):
                if mode == "sets":
                    return f[x]
                y = 0
                for j in range(skip, len(f)):
                    if x & (1 << (j-skip)):
                        y ^= f[j]
                return y

            def compose(f, g):
                return tuple(apply(g, y) for y in f)

            ab, ad, bc = map(known, ((0, 1, 2), (0, 1, 0), (0, 0, 0, 1)))
            ac = compose(ab, bc)
            bd = [f for f in tables(4, 2) if compose(ab, f) == ad]
            dc = [g for g in tables(2, 2) if compose(ad, g) == ac]
            self.assertEqual((len(bd), len(dc)), (4 if mode == "free" else 2, 1))
            self.assertFalse(any(compose(f, g) == bc for f, g in product(bd, dc)))
            self.assertFalse(any(compose(ad, f) == ab for f in tables(2, 4)))
            self.assertFalse(any(compose(ac, f) == ad for f in tables(2, 2)))

    def test_all_fences(self):
        kinds = "=x!OB"
        for r in range(2, 9):
            ranks, arrows = network(kinds, r)
            for i, kind in enumerate(kinds):
                for mode in ("sets", "free", "reduced"):
                    for mask in range(1 << r):
                        feasible = can_link(ranks, arrows, i, r, mask, mode)
                        self.assertEqual(feasible, mask < 2**r-1 or kind in "=O"
                                         or (kind in "xB" and mode != "sets"))

    def test_integral_twins(self):
        for r in range(2, 9):
            ranks, old = network("O!!", r)
            sizes, new = network("B!!", r)
            self.assertEqual(ranks, sizes)
            self.assertEqual(old.keys(), new.keys())
            for inverse in (False, True):
                change = {v: twin_words(v, size, r, inverse) for v, size in ranks.items()}
                for v, words in change.items():
                    back = twin_words(v, ranks[v], r, not inverse)
                    self.assertEqual(words[0], (1,))
                    for i, word in enumerate(words, 1):
                        self.assertEqual(sum(1 if x > 0 else -1 for x in word), 1)
                        self.assertEqual(substitute(back, word), (i,))
                before, after = (new, old) if inverse else (old, new)
                for (src, dst), table in before.items():
                    on_letters = tuple((x+1,) for x in after[src, dst])
                    for i, x in enumerate(table):
                        self.assertEqual(substitute(on_letters, change[src][i]), change[dst][x])

    def test_all_cost_pairs(self):
        for n in range(2, 7):
            for f in range(2, n+1):
                for s in range(f, n+1):
                    for r in (2, 3, 5):
                        kinds = "!"*f+"B"*(s-f)+"O"*(n-s)
                        ranks, arrows = network(kinds, r)
                        self.assertEqual(len(ranks), n*(2*r+2))
                        self.assertLessEqual(max(ranks.values()), 4)
                        for mode in ("sets", "free", "reduced"):
                            failed = [i for i in range(n) if not can_link(
                                ranks, arrows, i, r, (1 << r)-1, mode)]
                            expected = s if mode == "sets" else f
                            self.assertEqual(len(failed), expected)
                            orders = list(axes(n, r, failed))
                            self.assertEqual(len(orders), expected)
                            pos = [{v: j for j, v in enumerate(order)} for order in orders]
                            for i in range(n):
                                linked = sum(1 << j for j in range(r) if all(
                                    rank["A", i] < rank["U", i, j] for rank in pos))
                                self.assertTrue(can_link(ranks, arrows, i, r, linked, mode))

    def test_twin_restrictions(self):
        # Check all possible single breaks with the stars fixed. For a complete
        # row, forget the starts and allow the left test to exchange the labels.
        for r in range(2, 9):
            ranks, old = network("O!!", r)
            _, new = network("B!!", r)

            def position(v):
                if v[1] != 0 or v[0] == "A":
                    return -1
                if v[0] in ("L", "R"):
                    return 0 if v[0] == "L" else 2*r
                return 2*v[2]+(1 if v[0] == "U" else 2)

            swap = (0, 3, 2, 1)
            for cut in [None, *range(2*r+1)]:
                def rename(v, x):
                    j = position(v)
                    if j < 0 or j == 2*r:
                        return x
                    if j == 0:
                        return 1-x if cut is None else x
                    if cut is None:
                        x = (2, 3, 0, 1)[x]
                    elif j > cut:
                        x = swap[x]
                    return swap[x] if j == 2*r-1 else x

                for v, size in ranks.items():
                    self.assertEqual({rename(v, x) for x in range(size)}, set(range(size)))
                    if cut is not None:
                        self.assertEqual(rename(v, 0), 0)
                for (src, dst), table in old.items():
                    if cut in (position(src), position(dst)) or (cut is None and src[0] == "A"):
                        continue
                    for i, x in enumerate(table):
                        self.assertEqual(new[src, dst][rename(src, i)], rename(dst, x))

    def test_first_visible_difference(self):
        # Transport both tests to the common palette. Try every possible relabeling.
        _, old = network("O!", 2)
        _, new = network("B!", 2)
        L = old[("U", 0, 0), ("L", 0)]
        R = old[("U", 0, 1), ("R", 0)]
        right = new[("U", 0, 1), ("V", 0, 0)]
        blocked = tuple(R[right.index(i)] for i in range(4))
        relabel = []
        for perm in permutations(range(4)):
            for a, b in product(permutations(range(2)), repeat=2):
                if all(a[L[i]] == L[j] and b[R[i]] == blocked[j] for i, j in enumerate(perm)):
                    relabel.append((perm, a, b))
        self.assertEqual(len(relabel), 2)
        self.assertTrue(all(p[0] != 0 and a != b for p, a, b in relabel))

    def test_four_colors_are_needed(self):
        # Compare both fiber sizes and the binary rank of the joint test.
        for n in range(1, 5):
            signatures = {False: set(), True: set()}
            for a, b in product(range(1, 1 << (n-1)), repeat=2):
                span = {0}
                for i in range(n):
                    x, y = (a >> i) & 1, (b >> i) & 1
                    column = (1 << x) | (1 << (2+y))
                    span.update({z ^ column for z in span})
                rank = len(span).bit_length()-1
                signatures[bool(a & b)].add((a.bit_count(), b.bit_count(), rank))
            self.assertEqual(signatures[True] & signatures[False],
                             {(2, 1, 3), (1, 2, 3)} if n == 4 else set())

    def test_broken_path_relabeling(self):
        for r in range(2, 9):
            ranks, old = network("==", r)
            for kind, perm in (("x", (0, 2, 1, 3)), ("!", (0, 3, 2, 1))):
                _, new = network(kind+"=", r)
                for cut in range(2*r-1):
                    def position(v):
                        return 2*v[2]+int(v[0] == "V") if v[1] == 0 and len(v) == 3 else -1

                    def rename(v, x):
                        return perm[x] if ranks[v] == 4 and position(v) > cut else x

                    for (src, target), table in old.items():
                        if cut in (position(src), position(target)):
                            continue
                        for a, b in enumerate(table):
                            self.assertEqual(rename(target, b), new[src, target][rename(src, a)])

    def test_order_intersections(self):
        for n, r in product(range(2, 7), range(2, 6)):
            ranks, arrows = network("="*n, r)
            for mask in range(1 << n):
                special = [i for i in range(n) if mask >> i & 1]
                orders = list(axes(n, r, special))
                self.assertEqual(len(orders), max(2, len(special)))
                relations = []
                for order in orders:
                    self.assertEqual(len(order), len(ranks))
                    self.assertEqual(set(order), set(ranks))
                    relations.append(set(combinations(order, 2)))
                common = set.intersection(*relations)
                expected = set(arrows)
                for i in range(n):
                    omitted = r-1 if len(special) > 1 and special[1] == i else 0
                    for j in range(r):
                        if i not in special or j != omitted:
                            expected.add((("A", i), ("U", i, j)))
                    for j in range(r-1):
                        expected.add((("A", i), ("V", i, j)))
                self.assertEqual(common, expected)


if __name__ == "__main__":
    unittest.main()
