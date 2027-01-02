"""Numbers and small exhaustive checks for research/universal/mixed_motion.md.

    python -B lab/mixed_motion.py

* rooms_bound     the bound of Basu, Pollack and Roy on the cells of sign conditions
* block_tests     the signs that decide whether two turned blocks have disjoint interiors
* serves          does one hidden part with these places enforce "at least one of n is on"?
* chinese_rings   length of the shortest solution
* next_number     a circuit of NAND gates that tells whether two numbers differ by one
"""
from fractions import Fraction
from itertools import product
from math import comb, log10


def rooms_bound(s, d, k, dim):
    """Connected pieces of all sign conditions of s polynomials of degree at most d in k
    variables on a set of dimension dim that is defined by polynomials of degree at most d."""
    return sum(comb(s, j) * 4 ** j for j in range(dim + 1)) * d * (2 * d - 1) ** (k - 1)


# ---------------------------------------------------------------- blocks that turn

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def block_tests(A, B):
    """A block is (center, three unit edge directions, three half lengths). Returns a list of
    directions, and for each direction the values of its polynomials."""
    (ca, ea, ha), (cb, eb, hb) = A, B
    t = tuple(y - x for x, y in zip(ca, cb))
    rows = []

    def add(u, terms):
        row = []
        for side in (1, -1):
            for signs in product((1, -1), repeat=len(terms)):
                row.append(side * dot(u, t) - sum(e * h * dot(u, v) for e, (v, h) in zip(signs, terms)))
        rows.append(row)

    for i in range(3):
        # the half length along the direction itself is a constant, so it needs no sign
        rows.append([side * dot(ea[i], t) - ha[i] - sum(e * h * dot(ea[i], v)
                     for e, v, h in zip(signs, eb, hb))
                     for side in (1, -1) for signs in product((1, -1), repeat=3)])
        rows.append([side * dot(eb[i], t) - hb[i] - sum(e * h * dot(eb[i], v)
                     for e, v, h in zip(signs, ea, ha))
                     for side in (1, -1) for signs in product((1, -1), repeat=3)])
    for i in range(3):
        for j in range(3):
            add(cross(ea[i], eb[j]), [(ea[k], ha[k]) for k in range(3) if k != i]
                + [(eb[k], hb[k]) for k in range(3) if k != j])
    return rows


def apart(A, B):
    """Disjoint interiors, decided from the signs alone."""
    for row in block_tests(A, B):
        half = len(row) // 2
        for part in (row[:half], row[half:]):
            # one value is strictly positive unless the direction is zero
            if all(v >= 0 for v in part) and any(v > 0 for v in part):
                return True
    return False


# ------------------------------------------------------------- one hidden part

def joined(places, edges):
    places = set(places)
    if not places:
        return True
    todo, seen = [next(iter(places))], set()
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        todo += [q for q in edges[p] if q in places and q not in seen]
    return seen == places


def serves(n, need, edges):
    """need[q] is the set of switches (bits) that must be on while the hidden part is at q.
    The part moves along edges. True if the machine is exactly "at least one of n is on"."""
    if any(m == 0 for m in need):
        return False
    for on in range(1, 1 << n):
        free = [q for q, m in enumerate(need) if m & ~on == 0]
        if not free or not joined(free, edges):
            return False
    # a switch can be turned while the part stands still: the free places only grow, and
    # every smaller setting has a free place, so nothing else is needed
    return True


def path(m):
    return [[q for q in (p - 1, p + 1) if 0 <= q < m] for p in range(m)]


def ring(m):
    return [[(p - 1) % m, (p + 1) % m] for p in range(m)]


def cylinder(m, h):
    index = lambda a, z: z * m + a % m
    return [[index(a - 1, z), index(a + 1, z)] + [index(a, w) for w in (z - 1, z + 1) if 0 <= w < h]
            for z in range(h) for a in range(m)]


def exists(n, edges):
    return any(serves(n, need, edges) for need in product(range(1, 1 << n), repeat=len(edges)))


def moebius_torus():
    """Seven points, 21 edges and 14 triangles on a torus."""
    return [tuple(sorted(((i + a) % 7 for a in t))) for i in range(7) for t in ((0, 1, 3), (0, 2, 3))]


# ------------------------------------------------------------ many parts, many stops

def chinese_rings(n):
    """Ring 1 is always free. Ring i+1 is free when ring i is on and rings 1 to i-1 are off."""
    start, goal, dist, todo = (1 << n) - 1, 0, {(1 << n) - 1: 0}, [(1 << n) - 1]
    for s in todo:
        if s == goal:
            return dist[s]
        for i in range(n):
            if i == 0 or s & ((1 << i) - 1) == 1 << (i - 1):
                t = s ^ (1 << i)
                if t not in dist:
                    dist[t] = dist[s] + 1
                    todo.append(t)
    return None


class Circuit:
    def __init__(self, inputs):
        self.inputs, self.gates = inputs, []

    def nand(self, a, b):
        self.gates.append((a, b))
        return self.inputs + len(self.gates) - 1

    def no(self, a):
        return self.nand(a, a)

    def both(self, a, b):
        return self.no(self.nand(a, b))

    def differ(self, a, b):
        c = self.nand(a, b)
        return self.nand(self.nand(a, c), self.nand(b, c))

    def value(self, x):
        v = list(x)
        for a, b in self.gates:
            v.append(1 - v[a] * v[b])
        return v


def next_number(m):
    """Inputs: m bits of x, then m bits of y, lowest first. Output: x and y differ by one."""
    c = Circuit(2 * m)
    d = [c.differ(i, m + i) for i in range(m)]
    answers = []
    for low in (0, m):
        # adding one: the carry reaches bit i when all lower bits are 1, and then bit i changes
        good, carry = d[0], low
        for i in range(1, m):
            wrong = c.differ(d[i], carry)
            good = c.both(good, c.no(wrong))
            carry = c.both(carry, low + i)
        answers.append(c.both(good, c.no(carry)))
    c.out = c.nand(c.no(answers[0]), c.no(answers[1]))
    return c


def parts(m):
    """Moving parts of the box of Theorem 2 for the numbers of m bits."""
    return 14 * m + 10 * len(next_number(m).gates) + 7


def main():
    print("flat key, 10 rectangles:", f"{rooms_bound(320, 2, 4, 3):.3g}")
    print("burr of six pieces: 10 to the power", round(log10(rooms_bound(144000, 3, 60, 30)), 1))
    for m in (3, 10, 20):
        print(f"counting with {m} bits: {parts(m)} parts, {2 ** m - 1} changes")
    print("rings:", [chinese_rings(n) for n in range(1, 11)])


if __name__ == "__main__":
    main()
