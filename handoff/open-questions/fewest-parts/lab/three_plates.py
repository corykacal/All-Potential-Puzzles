"""Three bars that are every puzzle on n states with few places in all. Constructors for research/bars/three_plates.md.

shared(n, edges)                 two rulers with three places for each two states and a latch of seven, 3n + 7 places for even n
long_pair(n, edges, A, M, N)     two long rulers and a short latch, about 1.732 n places
triple(n, edges, A, M, N)        three long rulers, about 1.5 n places. Its stations are connected but may hide loops

Each returns a Bars record: size, tables, sign, labels. tables[0][x] is the set of places y of bar v that are open for place x
of bar u, tables[1][x] the same for bar w, tables[2][y] the places of w that are open for y. A pose (x, y, z) is legal when all
three pairs are open. sign(pose) is the state it shows, or None on the way. The reading does not depend on edges.
The states are 0..n-1. In the long machines n may be any number up to h*A, see spare().

Run  python -B lab/three_plates.py 1000  for the best totals at n = 1000.
"""
from collections import namedtuple
from itertools import combinations
import sys

Bars = namedtuple('Bars', 'size tables sign labels')


def assemble(u, v, w, P, Q, R, sign):
    tables = ([{j for j, y in enumerate(v) if P(x, y)} for x in u],
              [{k for k, z in enumerate(w) if Q(x, z)} for x in u],
              [{k for k, z in enumerate(w) if R(y, z)} for y in v])
    return Bars((len(u), len(v), len(w)), tables, lambda p: sign(u[p[0]], v[p[1]], w[p[2]]), (u, v, w))


def poses(m):
    P, Q, R = m.tables
    return {(i, j, k) for i, row in enumerate(P) for j in row for k in Q[i] & R[j]}


def joined(edges):
    return {tuple(sorted(e)) for e in edges}


# ---------------------------------------------------------------- three places for two states

def shared(n, edges):
    """A ruler shows k0 r k1, k2 r k3, ... The latch: u even, both even, v even, u odd and v even, u odd, both odd, v odd."""
    E = joined(edges)
    ruler = [x for i in range(0, n, 2) for x in [('k', i), ('r', i//2), ('k', i+1)] if x != ('k', n)]
    jobs = [((0,), None), ((0,), (0,)), (None, (0,)), ((1,), (0,)), ((1,), None), ((1,), (1,)), (None, (1,))]

    def P(x, y):
        if 'r' in (x[0], y[0]):
            return True
        i, j = x[1], y[1]
        return i == j or (min(i, j), max(i, j)) in E and (i < j if i % 2 == j % 2 else i % 2 == 1)

    def side(t):
        def fine(x, c):
            want, other = jobs[c][t], jobs[c][1-t]
            return want is None or (x[1] % 2 in want if x[0] == 'k' else other is None and 2*x[1]+want[0] < n)
        return fine

    def sign(x, y, c):
        on_u, on_v = jobs[c]
        i = None if on_u is None else x[1] if x[0] == 'k' else 2*x[1]+on_u[0]
        j = None if on_v is None else y[1] if y[0] == 'k' else 2*y[1]+on_v[0]
        return j if i is None else i if j is None or i == j else None
    return assemble(ruler, ruler, list(range(7)), P, side(0), side(1), sign)


# ---------------------------------------------------------------- common parts of the long machines

def pairs(A):
    """Jobs: pairs of atoms, equal ones included."""
    return [(a, b) for a in range(A) for b in range(a, A)]


def wards(n, A):
    return -(-n//A)


def post(E, n, h, a, j, b, i):
    """Is the cell between state (a, j) on rails and state (b, i) on blocks open? Spare states hang on state 0."""
    p, q = sorted((a*h+j, b*h+i))
    return p != q and (a != b or j < i) and ((p, q) in E or p == 0 and q >= n)


def jobs_on(tiles, jobs):
    """Slots of a latch for the jobs on its plate, ten for each."""
    out = []
    for (t, al, sd), (a, b) in zip(tiles, jobs):
        out += [('T', a), ('C0', a), ('C', a, sd), ('J', al, sd, a), ('H', al, sd, a), ('D', t, al, sd, a, b),
                ('C', b, sd), ('C0', b), ('T', b), ('Z',)]
    return out


HUB = 'dce'                     # the three hub places of an atom


# ---------------------------------------------------------------- two long rulers

def long_pair(n, edges, A, M, N):
    """u: wards of g ro r m x J and N posts places. v: wards of M rails k s k, then the hub. w: slots."""
    h, E = wards(n, A), joined(edges)
    tiles, jobs = [(t, al, sd) for t in range(N) for al in range(M) for sd in (0, 2)], pairs(A)
    assert len(tiles) >= len(jobs)
    use = dict(zip(tiles, jobs))
    u = [(c, i) for i in range(h) for c in ['g', 'ro', 'r', 'm', 'x', 'J']+list(range(N))]
    v = [((al, sd), i) for i in range(h) for al in range(M) for sd in range(3)]+[(c, a) for a in range(A) for c in HUB]
    w = [('Z',)]+jobs_on(tiles, jobs)

    def P(x, y):
        c, i = x
        if y[0] in ('d', 'c', 'e'):
            return c in {'d': ('r',), 'c': ('ro', 'r'), 'e': ('r', 'm', 'x')}[y[0]]
        (al, sd), j = y
        if sd == 1 or c == 'r':
            return True
        if c == 'J':
            return i == j
        return (c, al, sd) in use and post(E, n, h, use[c, al, sd][0], j, use[c, al, sd][1], i)

    def Q(x, s):
        c = x[0]
        return {'Z': c == 'x', 'T': c in ('ro', 'r', 'x'), 'C0': c in ('ro', 'x'), 'C': c != 'g', 'J': c in ('J', 'x'),
                'H': True, 'D': c == 'x' or c == (s+(None,))[1]}[s[0]]

    def R(y, s):
        k = s[0]
        if y[0] in ('d', 'c', 'e'):
            return y[0] == 'e' or k == 'T' or k in ('C0', 'C') and y == ('c', s[1])
        al, sd = y[0]
        if k in ('T', 'Z'):
            return k == 'T'
        if k in ('C0', 'C'):
            return sd == 1 or k == 'C' and sd == s[2]
        if k == 'D':
            return (al, sd) == s[2:4]
        return (al, sd) == s[1:3] or k == 'H' and (al, sd) == (s[1], 1)

    def sign(x, y, s):
        k = s[0]
        if y[0] == 'e' and not (k == 'T' and x[0] != 'x'):
            p = y[1]*h+x[1]
        elif k in ('T', 'C0', 'C'):
            p = s[1]*h+x[1]
        elif k in 'JH':
            p = s[3]*h+y[1]
        else:                                                   # a door
            p, q = sorted((s[4]*h+y[1], s[5]*h+x[1]))
            return 0 if q >= n else None
        return p if p < n else 0
    return assemble(u, v, w, P, Q, R, sign)


def long_pair_total(n, A, M, N):
    h = wards(n, A)
    return h*(N+6)+3*h*M+3*A+5*A*(A+1)+1


# ---------------------------------------------------------------- three long rulers

SPECIAL = {'u': ['g', 'ro', 'r', 'm', 'x', 'y', 'z', 'x*', 'm*', 'r*', 'ro*', 'J'],
           'w': ['g', 'ro', 'r', 'm', 'x', 'y', 'z', 'xq', 'mq', 'rq', 'roq', 'J']}


def share(A, M, N):
    """Jobs for the plates u-v, w-v and w-u, as even as the plates allow."""
    jobs = pairs(A)
    big, small = 6*N*M, 6*N*N
    assert 2*big+small >= len(jobs)
    first = min(big, (len(jobs)+2)//3)
    second = min(big, (len(jobs)-first+1)//2)
    if len(jobs)-first-second > small:
        first = second = big
    return jobs[:first], jobs[first:first+second], jobs[first+second:]


def triple(n, edges, A, M, N):
    """Each of the three pairs of bars is a plate. Slots on w serve u-v, slots on u serve w-v, slots on v serve w-u."""
    h, E = wards(n, A), joined(edges)
    use_p, use_r, use_q = share(A, M, N)
    on_v = [(t, al, sd) for t in range(3*N) for al in range(M) for sd in (0, 2)]
    on_u = [(t, al, sd) for t in range(3*N) for al in range(N) for sd in (0, 2)]
    up, ur, uq = dict(zip(on_v, use_p)), dict(zip(on_v, use_r)), dict(zip(on_u, use_q))

    def slots(name, tiles, jobs):
        return [(name,)+s for s in jobs_on(tiles, jobs)]
    lw = [('P', 'end'), ('P', 'Z')]+slots('P', on_v, use_p)
    lu = [('R', 'end'), ('R', 'H', 0, 0, 0), ('R', 'J', 0, 0, 0), ('R', 'C', 0, 0), ('R', 'C0', 0), ('R', 'T', 0), ('R', 'Z')]
    lu += slots('R', on_v, use_r)
    lv = [('Q', 'end'), ('Q', 'Z', '*')]
    for a in range(A):
        lv += [('Q', 'T', a, '*'), ('Q', 'C0', a, '*'), ('Q', 'C', a, 0, '*'), ('Q', 'J*', a, '*'), ('Q', 'T*', a, '*'),
               ('Q', 'C0*', a, '*'), ('Q', 'C*', a, '*'), ('Q', 'Z', '*')]
    lv += [('Q', 'Z')]+slots('Q', on_u, use_q)
    hub = [('h', c, a) for a in range(A) for c in HUB]

    def ruler(bar):
        return [('f',)]+[(c, i) for i in range(h) for c in SPECIAL[bar]+list(range(3*N))]
    u, w = ruler('u')+hub+lu, ruler('w')+hub+lw
    v = [('o',)]+[((t//3, t % 3), i) for i in range(h) for t in range(3*M)]+hub+lv

    def slot(p):
        return p[0] in ('P', 'Q', 'R')

    def in_hub(p):
        return p[0] == 'h'

    def block(s, c, x='x', r='r', ro='ro'):
        """Slot s and the place c of the bar whose wards are blocks."""
        k = s[1]
        if k == 'D':
            return c == x or c == s[2]
        return {'Z': c == x, 'T': c in (ro, r, x), 'C0': c in (ro, x), 'C': c not in ('g', 'f'), 'J': c in ('J', x),
                'H': True, 'end': c in ('y', 'z', x)}[k]

    def rail(s, y):
        """Slot s and the place y of the bar with rails: (rail, side), 'pure', a hub place, or None for all others."""
        k = s[1]
        if y is not None and y[0] == 'h':
            return y[1] == 'e' or k == 'T' or k in ('C0', 'C') and y[1:] == ('c', s[2])
        if k in ('T', 'Z', 'end'):
            return k == 'T'
        if y is None:
            return False
        if y == 'pure':
            return k in ('C0', 'C')
        if k in ('C0', 'C'):
            return y[1] == 1 or k == 'C' and y[1] == s[3]
        return y == s[3:5] if k == 'D' else y == s[2:4] or k == 'H' and y == (s[2], 1)

    def role(x):
        """A place of ruler u seen as a place with rails for the plate w-u."""
        return 'pure' if x[0] in ('f', 'r*') else (x[0]//3, x[0] % 3) if isinstance(x[0], int) else None

    def place(p):
        return 3*p[2]+HUB.index(p[1])

    def corner(p, q):
        """The line of atom a runs from the slots to e_a and turns there."""
        return q[1] == 'e' and place(p) >= place(q) or p[1] == 'e' and place(q) >= place(p)

    first = lu[0]

    def P(x, y):
        if slot(x):
            if y[0] == 'o' or y == ((0, 0), 0):
                return x == first or y[0] != 'o' and rail(x, (0, 0))
            return not slot(y) and rail(x, y if in_hub(y) else y[0])
        if y[0] == 'o':
            return True
        if in_hub(x):
            if slot(y):
                return x[1] == 'e' if y[1] in ('J*', 'T*', 'C0*', 'C*') else rail(y, x)
            return in_hub(y) and corner(x, y)
        c = x[0]
        if slot(y):
            k, star = y[1], y[-1] == '*'
            if star and c == 'x*':
                return True
            if k in ('J*', 'T*', 'C0*', 'C*'):
                return c in {'J*': ('ro*',), 'T*': ('ro*', 'r*'), 'C0*': ('ro*',), 'C*': ('ro*', 'r*', 'm*')}[k]
            return rail(y, role(x)) or k == 'end' and c in ('y', 'z', 'x*') or k == 'C' and star and c in ('ro*', 'm*')
        if in_hub(y):
            return c in {'d': ('r', 'y'), 'c': ('ro', 'r', 'y'), 'e': ('r', 'm', 'x', 'y', 'z')}[y[1]]
        (al, sd), j = y
        if sd == 1 or c in ('f', 'r'):
            return True
        if c == 'J':
            return x[1] == j
        return (c, al, sd) in up and post(E, n, h, up[c, al, sd][0], j, up[c, al, sd][1], x[1])

    def Q(x, z):
        if slot(x):
            return x == first and z[0] == 'f' or not slot(z) and not in_hub(z) and block(x, z[0])
        if in_hub(x):
            return z[0] == 'f' or z[0] in {'d': ('rq', 'z'), 'c': ('roq', 'rq', 'z'), 'e': ('rq', 'mq', 'xq', 'z', 'y')}[x[1]]
        c, d = x[0], z[0]
        if slot(z):
            return block(z, c)
        if in_hub(z):
            return c in {'d': ('r*', 'z'), 'c': ('ro*', 'r*', 'z'), 'e': ('r*', 'm*', 'x*', 'z', 'y')}[z[1]]
        q = role(x)
        if d in ('f', 'rq') or q == 'pure' or q and q[1] == 1:
            return True
        if d == 'J':
            return (q is not None or c == 'ro*') and x[1] == z[1]
        return q is not None and (d,)+q in uq and post(E, n, h, uq[(d,)+q][0], x[1], uq[(d,)+q][1], z[1])

    def R(y, z):
        d = z[0]
        if y[0] == 'o':
            return d == 'f'
        if slot(y):
            k, star = y[1], y[-1] == '*'
            if slot(z) or d == 'f':
                return False
            if in_hub(z):
                return z[1] == 'e' and (star or k == 'end') or k == 'T*' or k in ('C0*', 'C*') and z[1:] == ('c', y[2])
            if k in ('J*', 'T*', 'C0*', 'C*'):
                return k in ('T*', 'C*') or d == 'xq' or d == {'J*': 'J', 'C0*': 'rq'}[k]
            return block(y, d, 'xq', 'rq', 'roq')
        if in_hub(y):
            if in_hub(z):
                return corner(y, z)
            return rail(z, y) if slot(z) else d in {'d': ('r', 'y'), 'c': ('ro', 'r', 'y'), 'e': ('r', 'm', 'x', 'y', 'z')}[y[1]]
        if in_hub(z):
            return False
        (al, sd), j = y
        if slot(z):
            return rail(z, (al, sd))
        if sd == 1 or d in ('f', 'r'):
            return True
        if d == 'J':
            return j == z[1]
        return (d, al, sd) in ur and post(E, n, h, ur[d, al, sd][0], j, ur[d, al, sd][1], z[1])

    def sign(x, y, z):
        s = next((t for t in (x, y, z) if slot(t)), None)
        hubs = [t for t in (x, y, z) if in_hub(t)]
        if s is None:
            if len(hubs) < 2:
                return 0                                        # all bars on their rulers, or the handle of state 0
            p, q = hubs
            a = (q if q[1] == 'e' and place(p) >= place(q) else p)[2]
            i = (x if in_hub(z) else z)[1]
        else:
            k = s[1]
            b, r, top = {'P': (x, y, 'x'), 'R': (z, y, 'x'), 'Q': (z, x, 'xq')}[s[0]]
            if b == ('f',) and k != 'H':
                return 0
            if in_hub(b):                                       # u holds the ward, on the first part of the slots of v
                a, i = (b[2] if b[1] == 'e' and not (k == 'T*' and r[0] != 'x*') else s[2]), r[1]
            elif in_hub(r):
                a, i = (r[2] if r[1] == 'e' and not (k == 'T' and b[0] != top) else s[2]), b[1]
            elif k in ('T', 'C0', 'C'):
                a, i = s[2], b[1]
            elif k in ('T*', 'C0*', 'C*', 'J*'):
                a, i = s[2], r[1]
            elif k in 'JH':
                a, i = s[4], r[1]
            else:
                return 0 if max(s[5]*h+r[1], s[6]*h+b[1]) >= n else None
        return a*h+i if a*h+i < n else 0
    return assemble(u, v, w, P, Q, R, sign)


def triple_total(n, A, M, N):
    h = wards(n, A)
    return 2*(h*(3*N+12)+1)+3*h*M+1+9*A+5*A*(A+1)+2+7+3+8*A


# ---------------------------------------------------------------- the least totals of the three families

def best(n):
    """Least total of each family at n states, with its parameters (A, M, N)."""
    two = min((long_pair_total(n, A, M, -(-A*(A+1)//(4*M))), (A, M, -(-A*(A+1)//(4*M))))
              for A in range(1, 60) for M in range(1, 40))
    three = min((triple_total(n, A, M, N), (A, M, N)) for A in range(1, 80) for N in range(1, 16) for M in range(1, 40)
                if 12*N*M+6*N*N >= A*(A+1)//2)
    return 3*n+7+n % 2, two, three


if __name__ == '__main__':
    for text in sys.argv[1:] or ['100', '1000', '10000']:
        n = int(text)
        one, two, three = best(n)
        print(f'n = {n}: shared {one}, two long rulers {two[0]} with A, M, N = {two[1]}, three {three[0]} with {three[1]}')
