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


def short_list(n):
    """n good lengths below 8 n^2, from the quadratic residues of a prime between n and 2n."""
    p = n+1
    while p % 2 == 0 or any(p % q == 0 for q in range(3, p, 2)):
        p += 1
    full = [i + 2*p*(i*(i-1) % p) for i in range(p)]
    return [0] + full[2:n+1]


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


# Complete tables. Each row: name, X, Y, lengths in the order of the elements, multiplication table.
S3 = [(0, 1, 2), (2, 1, 0), (0, 2, 1), (2, 0, 1), (1, 2, 0), (1, 0, 2)]
TABLES = [
    ("C2 on 4 slots", (0, 3, 1, 2), (1, 0, 3, 2), [0, 4], cyclic(2)),
    ("S3 on 6 slots", (0, 2, 1, 4, 5, 3), (3, 4, 5, 1, 2, 0), [0, 2, 3, 4, 5, 6], table_of(S3)),
]


if __name__ == "__main__":
    for name, x, y, t, table in TABLES:
        print(name, t, is_table(x, y, t, table))
    for n in range(2, 9):
        t = short_list(n)
        print(n, t, good_lengths(t), link_test(cyclic(n), t) if n < 6 else "")
