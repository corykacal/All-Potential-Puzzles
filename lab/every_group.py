"""The square complex behind the theorem that every finite group has a table in one pass.

A group is given by its multiplication table on 0, ..., n-1 with 0 as the identity. The element g gets the
length t[g], with t[0] = 0. Three vertex groups are used: two cycles of order m and the product of a cycle
of order m with the group. For each g there is one square with the corner elements

    X^(t-1),   Y^t,   Z^(t-1),   Y^(-1) g^(-1).

The functions list the corners seen from each kind of vertex and measure the shortest closed walks.
"""


def lengths(n, step=4):
    """Lengths 0, 4, 12, 36, ... and a modulus. No two differences of distinct pairs agree modulo m."""
    t = [0] + [step*3**i for i in range(n-1)]
    return t, step*(2*3**max(n-2, 0)+1)


def cycle_corners(t, m):
    """Corners at a vertex with a cyclic group: edges (k, k + t_g - 1) among the residues modulo m."""
    return [(k, (k+s-1) % m, g) for g, s in enumerate(t) for k in range(m)]


def product_corners(table, t, m):
    """Corners at the third vertex: edges from (k, h, first) to (k, h, first) times Y^t_g or times g Y."""
    n = len(table)
    out = []
    for k in range(m):
        for h in range(n):
            for g in range(n):
                out.append(((k, h, 0), ((k+t[g]) % m, h, 1), ("turn", g)))
                out.append(((k, h, 0), ((k+1) % m, table[h][g], 1), ("answer", g)))
    return out


def neighbors(corners):
    out = {}
    for i, (a, b, _) in enumerate(corners):
        out.setdefault(a, []).append((b, i))
        out.setdefault(b, []).append((a, i))
    return out


def short_cycles(corners, starts):
    """All reduced closed walks of length at most four through the given corners, as tuples of corners."""
    near, out = neighbors(corners), []
    for first in starts:
        a, b, _ = corners[first]
        if a == b:
            out.append((first,))
        for c, second in near[b]:
            if second == first:
                continue
            if c == a:
                out.append((first, second))
            for d, third in near[c]:
                if third == second:
                    continue
                if d == a and third != first:
                    out.append((first, second, third))
                for e, fourth in near[d]:
                    if e == a and fourth not in (third, first):
                        out.append((first, second, third, fourth))
    return out


def check(table, t, m):
    """Three statements: no closed walk below length four at either kind of vertex, and no closed walk
    of length four at the third vertex through a corner Y^t_g. By symmetry one start per g suffices."""
    small = cycle_corners(t, m)
    large = product_corners(table, t, m)
    one = [i for i, (a, _, _) in enumerate(small) if a == 0]
    two = [i for i, (a, _, _) in enumerate(large) if a == (0, 0, 0)]
    first = all(len(c) >= 4 for c in short_cycles(small, one))
    walks = short_cycles(large, two)
    second = all(len(c) >= 4 for c in walks)
    third = not any(large[i][2][0] == "turn" for c in walks for i in c)
    return first, second, third


if __name__ == "__main__":
    for n in range(2, 7):
        cyclic = [[(a+b) % n for b in range(n)] for a in range(n)]
        t, m = lengths(n)
        print(n, t, m, check(cyclic, t, m))
