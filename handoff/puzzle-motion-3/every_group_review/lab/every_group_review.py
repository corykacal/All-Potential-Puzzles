"""Independent check of the square complex for one-pass tables, and complete small tables.

Permutations are tuples p with p[i] the new place of slot i. Products act from the right end first.
A table for a group is a pair X, Y with one length per element such that X^t Y^t (XY)^(-t) at these
lengths is a faithful copy of the group.
"""
from collections import deque


def compose(a, b):
    return tuple(a[i] for i in b)


def inverse(a):
    out = [0]*len(a)
    for i, v in enumerate(a):
        out[v] = i
    return tuple(out)


def run(x, y, t):
    """Follow every slot through t moves (XY)^(-1), then t moves Y, then t moves X, one move at a time."""
    undo_x, undo_y, out = inverse(x), inverse(y), []
    for s in range(len(x)):
        for _ in range(t):
            s = undo_y[undo_x[s]]
        for _ in range(t):
            s = y[s]
        for _ in range(t):
            s = x[s]
        out.append(s)
    return tuple(out)


def is_table(x, y, t, table):
    """The definition. The element g = 0, ..., n-1 has length t[g], and table[g][h] is the product."""
    answers = [run(x, y, k) for k in t]
    return len(set(answers)) == len(table) and all(
        compose(answers[g], answers[h]) == answers[table[g][h]] for g in range(len(table)) for h in range(len(table)))


def is_quotient(x, y, g_perm, t, table):
    """The relations of the infinite group: Y commutes with G and X^(t-1) Y^t Z^(t-1) Y^(-1) = g."""
    def power(p, k):
        if k < 0:
            return power(inverse(p), -k)
        out = tuple(range(len(p)))
        for _ in range(k):
            out = compose(out, p)
        return out
    z = inverse(compose(x, y))
    for g, k in enumerate(t):
        word = compose(compose(compose(power(x, k-1), power(y, k)), power(z, k-1)), inverse(y))
        if word != g_perm[g] or compose(y, g_perm[g]) != compose(g_perm[g], y):
            return False
    return len(set(g_perm)) == len(table) and all(
        compose(g_perm[g], g_perm[h]) == g_perm[table[g][h]] for g in range(len(table)) for h in range(len(table)))


def good_lengths(t):
    """The exact condition of the sharper theorem: 0 is there, 3 is not, and 1 together with t is a Sidon list."""
    p = [1] + list(t)
    sums = [a+b for i, a in enumerate(p) for b in p[i:]]
    return 0 in t and 3 not in t and len(set(sums)) == len(sums)


def difference_set(q):
    """Singer's q+1 residues modulo q^2+q+1 in which every nonzero difference occurs once. Here q = 2^k.

    They are the exponents i for which w^i has trace zero, where w generates the field with q^3 elements."""
    d = 3*(q.bit_length()-1)
    for low in range(1, 1 << d, 2):            # field polynomials x^d + low, until x is a generator
        poly, powers = (1 << d) | low, [1]
        while len(powers) < (1 << d):
            e = powers[-1] << 1
            e ^= poly if e >> d else 0
            if e == 1:
                break
            powers.append(e)
        if len(powers) == (1 << d)-1:
            break
    size, v = len(powers), q*q+q+1
    return [i for i in range(v) if powers[i] ^ powers[i*q % size] ^ powers[i*q*q % size] == 0], v


def short_list(n):
    """n good lengths below 4 n^2, from the difference set for a power of two between n and 2n."""
    q = 2
    while q < n:
        q *= 2
    s, v = difference_set(q)
    a = next(a for a in s if (a+1) % v in s)
    s = sorted((b-a) % v for b in s)           # now 0 and 1 are in the set
    if 3 in s:
        s = sorted((1-b) % v for b in s)
    return [b for b in s if b != 1][:n]


def corner_girths(table, t, m):
    """Shortest closed walk without backtracking through each kind of corner, in both links.

    Only the four corner words X^(t-1), Y^t, Z^(t-1), Y^(-1) g^(-1) are used. The links are homogeneous,
    so one corner of each kind is enough. Returns two dictionaries, with None for more than seven lines."""
    n = len(table)
    back = [row.index(0) for row in table]
    cyclic = [(k, (k+s-1) % m, ("X", g)) for g, s in enumerate(t) for k in range(m)]
    middle = []
    for k in range(m):
        for h in range(n):
            for g in range(n):
                middle.append(((1, k, h), (2, (k+t[g]) % m, h), ("turn", g)))
                middle.append(((2, k, h), (1, (k-1) % m, table[h][back[g]]), ("answer", g)))
    result = []
    for lines in (cyclic, middle):
        near, first, out = {}, {}, {}
        for i, (a, b, kind) in enumerate(lines):
            near.setdefault(a, []).append((b, i))
            near.setdefault(b, []).append((a, i))
            first.setdefault(kind, i)
        for kind, i in first.items():
            a, b, _ = lines[i]
            dist, queue, found = {a: 0}, deque([a]), 1 if a == b else None
            while queue and found is None:
                v = queue.popleft()
                if dist[v] == 7:
                    break
                for w, j in near[v]:
                    if j != i and w not in dist:
                        dist[w] = dist[v]+1
                        queue.append(w)
                        if w == b:
                            found = dist[w]+1
                            break
            out[kind] = found
        result.append(out)
    return result


def link_test(table, t, m=None):
    """Girth four everywhere and girth six at turns. This is what the proof needs."""
    m = m or 3*(max(t)+1)+1
    cyclic, middle = corner_girths(table, t, m)
    far = lambda v: 99 if v is None else v
    return (min(map(far, cyclic.values())) >= 4 and min(map(far, middle.values())) >= 4
            and all(far(v) >= 6 for (kind, _), v in middle.items() if kind == "turn"))


def cyclic(n):
    return [[(a+b) % n for b in range(n)] for a in range(n)]


def table_of(perms):
    place = {p: i for i, p in enumerate(perms)}
    return [[place[compose(a, b)] for b in perms] for a in perms]


def affine_c3():
    """C3 at the lengths 0, 4, 12 on the 27 numbers of the field F3[a]/(a^3 + 2a + 1): X(s) = x s, Y(s) = y s + 1."""
    def times(u, v):
        r = [0]*5
        for i in range(3):
            for j in range(3):
                r[i+j] += u[i]*v[j]
        for i in (4, 3):                       # a^3 = a + 2
            r[i-2] += r[i]
            r[i-3] += 2*r[i]
        return tuple(c % 3 for c in r[:3])
    slots = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    place = {s: i for i, s in enumerate(slots)}
    nonzero = slots[1:]
    for x in nonzero:
        for y in nonzero:
            big_x = tuple(place[times(x, s)] for s in slots)
            big_y = tuple(place[tuple((c+(i == 0)) % 3 for i, c in enumerate(times(y, s)))] for s in slots)
            if is_table(big_x, big_y, [0, 4, 12], cyclic(3)):
                return big_x, big_y


def regular(units, times):
    return [[units.index(times(a, b)) for b in units] for a in units]


def quaternion_product(a, b):
    return (a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
            a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0])


# Complete tables. Each row: name, X, Y, lengths in the order of the elements, multiplication table.
S3 = [(0, 1, 2), (2, 1, 0), (0, 2, 1), (2, 0, 1), (1, 2, 0), (1, 0, 2)]
Q8 = [tuple(s*(i == j) for j in range(4)) for s in (1, -1) for i in range(4)]       # 1, i, j, k, -1, -i, -j, -k
TABLES = [
    ("C2 on 4 slots", (0, 3, 1, 2), (1, 0, 3, 2), [0, 4], cyclic(2)),
    ("S3 on 6 slots", (0, 2, 1, 4, 5, 3), (3, 4, 5, 1, 2, 0), [0, 2, 3, 4, 5, 6], table_of(S3)),
    ("Q8 on 8 slots", (0, 1, 3, 4, 2, 6, 7, 5), (2, 5, 3, 1, 7, 6, 0, 4), [0, 2, 3, 5, 6, 8, 9, 11],
     regular(Q8, quaternion_product)),
]


# The least number of slots for nonabelian groups generated by two elements, found by every_group_tables.c.
# Name, slots, order of the group, X and Y as cycles on 1, 2, ..., lengths.
LEAST = [
    ("S3", 5, 6, "3 4 5", "1 2 3 4 5", "0 3 5 8 10 13"),
    ("D5", 5, 10, "2 3 4 5", "1 2 4/3 5", "0 3 10 12 15 22 24 27 36 48"),
    ("D6", 7, 12, "1 2/3 4/5 6 7", "1 3 7 4 6 2 5", "0 4 7 11 14 18 21 25 28 32 35 39"),
    ("Dic3", 7, 12, "3 4 5 6 7", "1 3/2 4 7 5 6", "0 5 6 10 15 16 20 26 30 36 40 50"),
    ("D4", 7, 8, "2 3/4 5 6 7", "1 2 4/3 5 6", "0 11 21 32 42 53 63 74"),
    ("C7:C3", 7, 21, "1 2/3 4 5 6 7", "1 3 5 6 2 4",
     "0 10 11 20 21 30 40 41 50 51 60 70 71 81 90 101 111 120 141 150 180"),
    ("Q8", 8, 8, "3 4 5/6 7 8", "1 3 4 2 6 7/5 8", "0 2 3 5 6 8 9 11"),
    ("C2^2:C4", 8, 16, "2 3/4 5 6 7 8", "1 4 7 5 8/2 3 6", "0 5 6 10 11 15 20 21 26 30 35 36 41 45 50 56"),
    ("A4", 8, 12, "3 4 5 6 7 8", "1 2 3 6 8 4 7", "0 13 18 39 56 69 74 95 112 125 130 151"),
    ("C5:C4", 8, 20, "2 3/4 5 6 7 8", "1 2 4/5 6 8 7",
     "0 21 22 42 43 63 64 84 106 126 127 147 148 168 190 210 232 252 274 336"),
    ("C3xD5", 8, 30, "2 3 4 5 6 7 8", "1 2 3 8/4 7",
     "0 14 15 28 42 43 56 70 71 84 98 99 112 126 127 140 154 155 168 182 196 210 224 238 252 280 308 336 364 392"),
    ("D7", 9, 14, "3 4 5 6 7 8 9", "1 3 7 6 2 5 8 9", "0 4 5 8 12 13 16 21 24 29 32 37 40 48"),
    ("D10", 9, 20, "2 3/4 5 6/7 8 9", "1 4/2 5 8 3 7 6", "0 3 4 6 9 10 12 16 18 22 24 28 30 34 36 40 42 46 48 54"),
    ("D9", 9, 18, "3 4 5 6 7 8 9", "1 2 3 5 8 4 6", "0 4 7 11 14 18 21 25 28 32 35 39 42 46 49 53 56 60"),
]


def from_cycles(n, text):
    """Cycles on 1, ..., n, separated by strokes, as a tuple on 0, ..., n-1."""
    p = list(range(n))
    for part in text.split("/"):
        c = [int(a)-1 for a in part.split()]
        for a, b in zip(c, c[1:]+c[:1]):
            p[a] = b
    return tuple(p)


def landau(n):
    """Landau's function for 0, ..., n: the largest order of a permutation of that many things."""
    best = [1]*(n+1)
    for p in range(2, n+1):
        if all(p % d for d in range(2, int(p**.5)+1)):
            for m in range(n, p-1, -1):
                power = p
                while power <= m:
                    best[m] = max(best[m], best[m-power]*power)
                    power *= p
    return best


def slots_needed(order):
    """A table for a group of this order on N slots needs order < g(3N). The least such N."""
    top = 30
    while landau(top)[-1] <= order:
        top *= 2
    g = landau(top)
    return next(n for n in range(1, top) if g[3*n] > order)


if __name__ == "__main__":
    for name, x, y, t, table in TABLES:
        print(name, t, is_table(x, y, t, table))
    for n in range(2, 9):
        t = short_list(n)
        print(n, t, good_lengths(t), max(t), "<", 4*n*n)
    print("least slots allowed by the period for the positions of a Rubik's cube:", slots_needed(43252003274489856000))
