"""Finite checks for research/spaces/one_opening.md.  Run time about 10 seconds.

1. Floating-core shell.  Gate positions form a circle with one vertex and one
   edge.  A q-simplex of the solution space is a word of gate positions in which
   equal neighbours cancel.  The checker computes the homology of the subspace
   of words with at most m crossings, modulo two primes.
2. Nondegenerate sphere classes.  For middle group <x> and upper group <x,d>
   it checks that the group words used to detect the cube boundaries lie in
   different orbits, and that the first stay separates different choices.
"""
from itertools import product


def rank(rows, p):
    """Rank of sparse rows {column: value} modulo p."""
    pivots, r = {}, 0
    for row in rows:
        row = {c: v % p for c, v in row.items() if v % p}
        while row:
            c = max(row)
            if c not in pivots:
                inv = pow(row[c], -1, p)
                pivots[c] = {k: v * inv % p for k, v in row.items()}
                r += 1
                break
            f = row[c]
            for k, v in pivots[c].items():
                w = (row.get(k, 0) - f * v) % p
                if w:
                    row[k] = w
                else:
                    row.pop(k, None)
    return r


def cancel(word):
    out = []
    for a in word:
        if out and out[-1] == a:
            out.pop()
        else:
            out.append(a)
    return tuple(out)


def face(word, i, q):
    new = []
    for t in word:                       # t zeros followed by q+1-t ones; 0 is base
        if t and i < t:
            t -= 1
        if t == q:                       # constant simplex
            t = 0
        new.append(t)
    return cancel(new)


def shell_homology(m, p):
    cells = []
    for q in range(m + 2):
        found = []
        for n in range(m % 2, m + 1, 2):
            if n < q:
                continue                 # degenerate: some threshold is unused
            for w in product(range(q + 1), repeat=n):
                if set(range(1, q + 1)) <= set(w) and all(
                        a != b for a, b in zip(w, w[1:])):
                    found.append(w)
        cells.append({w: i for i, w in enumerate(found)})
    ranks = [0]
    for q in range(1, m + 2):
        rows = []
        for w in cells[q]:
            row = {}
            for i in range(q + 1):
                f = face(w, i, q)
                j = cells[q - 1].get(f)
                if j is not None:
                    row[j] = row.get(j, 0) + (-1) ** i
            rows.append(row)
        ranks.append(rank(rows, p))
    return [len(cells[q]) - ranks[q] - ranks[q + 1] for q in range(m + 1)]


# Free group on x and d.  Letters are (name, exponent).
def mul(*parts):
    out = []
    for part in parts:
        for g, e in part:
            if out and out[-1][0] == g:
                e += out.pop()[1]
            if e:
                out.append((g, e))
    return tuple(out)


def inv(w):
    return tuple((g, -e) for g, e in reversed(w))


def orbit_form(stays):
    """Normal form under (..,y,y',..)~(..,y a,a^-1 y',..) with a a power of x."""
    done, carry = [], ()
    for y in stays[:-1]:
        y = mul(carry, y)
        if y and y[-1][0] == 'x':
            carry, y = (y[-1],), y[:-1]
        else:
            carry = ()
        done.append(y)
    return tuple(done + [mul(carry, stays[-1])])


def double_coset(w):
    w = list(w)
    if w and w[0][0] == 'x':
        w = w[1:]
    if w and w[-1][0] == 'x':
        w = w[:-1]
    return tuple(w)


def detection(j, goal, shifts):
    def d(n):
        return (('d', n),) if n else ()

    def x(e):
        return (('x', e),) if e else ()
    first = set()
    for n0 in shifts:
        n = [n0] + list(range(2, j + 2))
        last = mul(d(-sum(n)), goal)
        assert any(g == 'd' for g, _ in last)
        stays = [mul(d(n[0]), x(1), d(n[1]))]
        others = [d(n[i]) for i in range(2, j + 1)] + [last]
        orbits = {orbit_form([stays[0]] + [mul(x(e), v) for e, v in zip(es, others)])
                  for es in product((0, 1), repeat=j)}
        assert len(orbits) == 2 ** j
        own = double_coset(stays[0])
        assert own not in {double_coset(d(n[0])), double_coset(d(n[0] + n[1]))}
        first.add(own)
    assert len(first) == len(list(shifts))


if __name__ == '__main__':
    for m in range(7):
        for p in (2, 1000003):
            assert shell_homology(m, p) == [1] * (m + 1), (m, p)
    for j in range(1, 6):
        for goal in ((), (('x', 2),), (('d', 1), ('x', -1), ('d', 2))):
            detection(j, goal, range(1, 12))
    print('shell ranks through six crossings and sphere detection: ok')
