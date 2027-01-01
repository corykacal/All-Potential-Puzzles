"""Direct full-permutation checks for power_prime.md and prime_slots.md.

Inputs here are small p-groups already labeled by a regular p-ary tree.
The tests do not need to construct a Sylow embedding or a presentation.
"""
from itertools import product
import unittest

if __package__:
    from .test_power_tape import inverse, join, probe, repeat
else:
    from test_power_tape import inverse, join, probe, repeat


def stride(p):
    k = p
    while k < 5:
        k *= p
    return k


def compose(*rows):
    result = rows[0]
    for row in rows[1:]:
        result = join(result, row)
    return result


def wreath(sections, shift):
    p, size = len(sections), len(sections[0])
    return tuple((j+shift) % p * size + image
                 for j, row in enumerate(sections) for image in row)


def tree_group(p, r):
    if not r:
        yield (0,)
        return
    for sections in product(tree_group(p, r-1), repeat=p):
        for shift in range(p):
            yield wreath(sections, shift)


def factors(p, row):
    """Factor by transporting a two-factor decomposition around one cycle."""
    if len(row) == 1:
        return row, row
    size = len(row)//p
    shift = row[0]//size
    entries = [tuple(x % size for x in row[i:i+size])
               for i in range(0, len(row), size)]
    if not shift:
        pairs = [factors(p, branch) for branch in entries]
        return tuple(wreath(side, 0) for side in zip(*pairs))
    order = [j*shift % p for j in range(p)]
    a, b = factors(p, compose(*(entries[j] for j in order)))
    identity = tuple(range(size))
    wanted = [identity]*p
    wanted[0], wanted[shift] = a, b
    names = [identity]*p
    for j in order[:-1]:
        names[(j+shift) % p] = compose(inverse(entries[j]), names[j], wanted[j])
    change = wreath(names, 0)
    return tuple(compose(change, op, inverse(change)) for op in (
        wreath(wanted, 0), wreath([identity]*p, shift)))


def root_pair(p, exponent, target):
    copies = 1
    while exponent % p == 0:
        copies *= p
        exponent //= p
    row = repeat(target, pow(exponent, -1, len(target)))
    while copies > 1:
        row = wreath([row] + [tuple(range(len(row)))]*(p-1), 1)
        copies //= p
    return factors(p, row)


def torus(p, exponent, targets):
    """Compile signed square lamps directly, without telescoping."""
    k = stride(p)
    m = k*len(targets)
    lamps = {}
    for i, target in enumerate(targets):
        a, b = root_pair(p, exponent, target)
        t = k*i+2
        for x, y, row in [(t, 0, inverse(a)), (0, t, b)]:
            for dx, dy in product((0, 1), repeat=2):
                cell = ((x-dx) % m, (y-dy) % m)
                if cell in lamps:
                    raise AssertionError("overlapping squares")
                lamps[cell] = row if dx == dy else inverse(row)
    size = len(a)
    identity = tuple(range(size))
    xmove, ymove = [], []
    for y, x in product(range(m), repeat=2):
        xdest = y*m+(x+1) % m
        ydest = (y+1) % m*m+(x-1) % m
        xmove.extend(xdest*size+j for j in lamps.get((x, y), identity))
        ymove.extend(ydest*size+j for j in identity)
    return tuple(xmove), tuple(ymove), size


def compact(p, n, e):
    """An output of exact period n on the fewest possible slots."""
    M = stride(p)*n
    E = 1
    while e % (p*E) == 0:
        E *= p
    m = M//p
    if E == 1 or m == p:
        slots = tuple(range(M if E == 1 else p*p*E))
        return slots[1:]+slots[:1], tuple(x//p*p+(x-1) % p for x in slots)
    length = max(m, p*E)
    # A cyclic function killed by the r-th difference but not the (r-1)-st.
    r = min(length, E+m-2)
    f = [1]+[0]*(length-1)
    for _ in range(length-r):
        f = [(b-a) % p for a, b in zip(f, f[1:]+f[:1])]
    width = p*length
    xmove, ymove = [], []
    for z, x in product(range(p), range(width)):
        h, j = divmod(x, p)
        xmove.append((x+1) % width + z*width)
        lamp = f[h] if j == p-1 else 0
        ymove.append(h*p+(j-1) % p + ((z+lamp) % p)*width)
    return tuple(xmove), tuple(ymove)


class Prime(unittest.TestCase):
    def test_factors_inside_tree(self):
        for p, r, size in [(2, 3, 128), (3, 2, 81)]:
            group = set(tree_group(p, r))
            self.assertEqual(len(group), size)
            for row in group:
                a, b = factors(p, row)
                self.assertEqual(join(a, b), row)
                for side in (a, b):
                    self.assertIn(side, group)
                    self.assertEqual(repeat(side, p), tuple(range(len(side))))

    def test_noncommuting_tables(self):
        for p, exponent in [(2, 2), (2, 12), (3, 6), (5, 5)]:
            base = tuple(range(p))
            spin = base[1:]+base[:1]
            a = wreath([spin]+[base]*(p-1), 0)
            b = wreath([base]*p, 1)
            self.assertNotEqual(join(a, b), join(b, a))
            targets = [a, b]+[join(a, b)]*(p-2)
            x, y, size = torus(p, exponent, targets)
            m = stride(p)*p
            all_slots = tuple(range(len(x)))
            self.assertEqual(len(x), size*m*m)
            for op in (x, y, join(x, y)):
                self.assertEqual(repeat(op, m), all_slots)
                self.assertNotEqual(repeat(op, m//p), all_slots)
            for i in range(p+1):
                got = repeat(probe(x, y, stride(p)*i+2), exponent)
                target = targets[i % p]
                want = tuple(j//len(target)*len(target)+target[j % len(target)]
                             for j in range(size))
                self.assertEqual(got[:size], want)
                self.assertEqual(got[size:], all_slots[size:])

    def test_least_period_examples(self):
        for p, n, e, expected in [
                (2, 4, 3, 32), (3, 3, 2, 27),
                (2, 2, 2, 32), (2, 2, 12, 32), (2, 2, 8, 64),
                (2, 4, 48, 128), (3, 3, 3, 81), (3, 3, 9, 243),
                (3, 9, 54, 729), (5, 5, 5, 125), (5, 5, 25, 625),
                (5, 25, 10, 625), (7, 7, 14, 343)]:
            x, y = compact(p, n, e)
            self.assertEqual(len(x), expected)
            ident = tuple(range(expected))
            for op in (x, y, join(x, y)):
                self.assertEqual(repeat(op, expected), ident)
            # One full period of the raw powers is enough to certify every i.
            first = []
            for i in range(expected//stride(p)):
                w = repeat(probe(x, y, stride(p)*i+2), e)
                if i < n:
                    first.append(w)
                else:
                    self.assertEqual(w, first[i % n])
            self.assertNotEqual(first[0], first[n//p])

    def test_on_off(self):
        slots = tuple(range(32))
        x = tuple((j & 16) + (j+1) % 16 for j in slots)
        y = tuple(j ^ 4 if j % 4 == 0 else j ^ 16 if j % 16 == 2 else j
                  for j in slots)
        for op in (x, y, join(x, y)):
            self.assertEqual(repeat(op, 16), slots)
        self.assertEqual(repeat(probe(x, y, 2), 2), slots)
        self.assertEqual(repeat(probe(x, y, 10), 2),
                         tuple(j ^ 16 if j % 8 in (0, 1) else j for j in slots))


if __name__ == "__main__":
    unittest.main()
