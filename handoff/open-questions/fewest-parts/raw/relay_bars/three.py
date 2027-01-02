"""Three long bars, each pair a plate."""
from plates import *


def three(h, A, M, N, edges, pad=1):
    """u wards: 10 specials, g, J, 3N rail places. v wards: 3M rail places. w wards: 10 specials, g, J, 3N info places."""
    E = {tuple(sorted(e)) for e in edges}
    su = ['g', 'ro', 'r', 'm', 'x', 'y', 'z', 'x*', 'm*', 'r*', 'ro*', 'J']
    u = [('f',)]+[(c, i) for i in range(h) for c in su]
    u = [('f',)]
    for i in range(h):
        u += [(c, i) for c in su]+[(t, i) for t in range(3*N)]
    hub = [(c, a) for a in range(A) for c in 'dce']
    sw = ['g', 'ro', 'r', 'm', 'x', 'y', 'z', 'xq', 'mq', 'rq', 'roq', 'J']
    w = [('f',)]
    for i in range(h):
        w += [(c, i) for c in sw]+[(t, i) for t in range(3*N)]
    v = [('o',)]+[((t // 3, t % 3), i) for i in range(h) for t in range(3*M)]
    js = jobs(A)
    # tiles: plate P: (t of u ward, alpha of v, side);  R: (t of w, alpha of v, side);  Q: (t of w, alpha of u, side)
    tp = [(t, al, sg) for t in range(3*N) for al in range(M) for sg in (0, 2)]
    tq = [(t, al, sg) for t in range(3*N) for al in range(N) for sg in (0, 2)]
    assert 2*len(tp)+len(tq) >= len(js), (2*len(tp)+len(tq), len(js))
    k = len(js)
    a1 = min(len(tp), (k+2)//3)
    a2 = min(len(tp), (k-a1+1)//2)
    up, ur, uq = dict(zip(tp, js[:a1])), dict(zip(tp, js[a1:a1+a2])), dict(zip(tq, js[a1+a2:]))
    assert len(up)+len(ur)+len(uq) == k

    def sheet(use):
        out = []
        for (t, al, sg), (a, b) in use.items():
            out += [('T', a), ('C0', a), ('C', a, sg), ('J', al, sg, a), ('H', al, sg, a), ('D', t, al, sg),
                    ('C', b, sg), ('C0', b), ('T', b), ('Z',)]
        return out
    lp = [('P', 'end'), ('P', 'Z')]+[('P',)+s for s in sheet(up)]
    lr = [('R', 'end'), ('R', 'H', 0, 0, 0), ('R', 'J', 0, 0, 0), ('R', 'C', 0, 0), ('R', 'C0', 0), ('R', 'T', 0), ('R', 'Z')]
    lr += [('R',)+s for s in sheet(ur)]
    lq = [('Q', 'end'), ('Q', 'Z', '*')]
    for a in range(A):
        lq += [('Q', 'T', a, '*'), ('Q', 'C0', a, '*'), ('Q', 'C', a, 0, '*'), ('Q', 'J*', a, '*'), ('Q', 'T*', a, '*'),
               ('Q', 'C0*', a, '*'), ('Q', 'C*', a, '*'), ('Q', 'Z', '*')]
    lq += [('Q', 'Z')]+[('Q',)+s for s in sheet(uq)]
    u, v, w = u+[('h',)+p for p in hub]+lr, v+[('h',)+p for p in hub]+lq, w+[('h',)+p for p in hub]+lp
    PL = ('ro', 'r', 'm', 'x')
    QW = ('roq', 'rq', 'mq', 'xq')
    QU = ('ro*', 'r*', 'm*', 'x*')
    slot = lambda p: p[0] in ('P', 'Q', 'R')
    H = lambda p: p[0] == 'h'
    num = lambda c: isinstance(c, int)

    def block(s, c, names):
        """Does a slot admit the ward place c of the blocks bar?"""
        ro, r, m, x = names
        k = s[1]
        return {'Z': c == x, 'T': c in (ro, r, x), 'C0': c in (ro, x), 'C': c not in ('g', 'f'), 'J': c in ('J', x),
                'H': True, 'D': c == x or num(c) and s[2:3] == (c,), 'end': c in ('y', 'z', x)}[k]

    def rail(s, y):
        """Does a slot admit the place y of the rails bar?  y = ('S',), (alpha, side), hub place or None for other places"""
        k = s[1]
        if y is None:
            return k == 'T'
        if y[0] == 'h':
            return y[1] == 'e' or k == 'T' or k in ('C0', 'C') and y[1:] == ('c', s[2])
        if k in ('Z', 'end'):
            return False
        if k == 'T':
            return True
        if y == ('S',):
            return k in ('C0', 'C')
        al, sd = y
        if sd == 1:
            return k in ('C0', 'C') or k == 'H' and al == s[2]
        if k == 'C':
            return sd == s[3]
        if k in 'JH':
            return (al, sd) == s[2:4]
        return k == 'D' and (al, sd) == s[3:5]

    def L(p, q):
        """nested corner lines on hub x hub"""
        ip, iq = 3*p[2]+'dce'.index(p[1]), 3*q[2]+'dce'.index(q[1])
        return q[1] == 'e' and ip >= 3*q[2]+2 or p[1] == 'e' and iq >= 3*p[2]+2

    def post(a, j, b, i):
        p, q = a*h+j, b*h+i
        return (min(p, q), max(p, q)) in E and (a != b or j < i)

    def urail(x):
        """role of a K_u place as a rail place on plate Q"""
        if x[0] in ('f', 'r*'):
            return ('S',)
        return (x[0]//3, x[0] % 3) if num(x[0]) else None

    def P(x, y):
        if slot(x):
            if slot(y):
                return False
            if y[0] == 'o':
                return x == lr[0]
            if H(y):
                return rail(x, y)
            return rail(x, y[0]) or x == lr[0] and y == ((0, 0), 0)
        if H(x):
            if y[0] == 'o':
                return True
            if H(y):
                return L(x, y)
            if slot(y):
                if y[1] in ('J*', 'T*', 'C0*', 'C*'):
                    return x[1] == 'e'
                return rail(y, x)
            return False
        c = x[0]
        if y[0] == 'o':
            return True
        if slot(y):
            k, star = y[1], y[-1] == '*'
            if star and c == 'x*' or k == 'end' and c in ('y', 'z', 'x*'):
                return True
            if k == 'J*':
                return c == 'ro*'
            if k == 'T*':
                return c in ('ro*', 'r*', 'x*')
            if k == 'C0*':
                return c in ('ro*', 'x*')
            if k == 'C*':
                return c in QU
            if k == 'C' and star and c in QU:
                return True
            return rail(y, urail(x))
        if H(y):
            return c in {'d': ('r', 'y'), 'c': ('ro', 'r', 'y'), 'e': ('r', 'm', 'x', 'y', 'z')}[y[1]]
        (al, sd), j = y
        if sd == 1 or c in ('f', 'r'):
            return True
        if c == 'J':
            return x[1] == j
        if num(c) and (c, al, sd) in up:
            a, b = up[c, al, sd]
            return post(a, j, b, x[1])
        return False

    def Q(x, z):
        if slot(x):
            if slot(z) or H(z):
                return False
            return x == lr[0] and z[0] == 'f' or block(x, z[0], PL)
        if H(x):
            if H(z) or slot(z):
                return False
            return z[0] == 'f' or z[0] in {'d': ('rq', 'z'), 'c': ('roq', 'rq', 'z'), 'e': ('rq', 'mq', 'xq', 'z', 'y')}[x[1]]
        c = x[0]
        if slot(z):
            return block(z, c, PL)
        if H(z):
            return c in {'d': ('r*', 'z'), 'c': ('ro*', 'r*', 'z'), 'e': ('r*', 'm*', 'x*', 'z', 'y')}[z[1]]
        d = z[0]
        role = urail(x)
        if d in ('f', 'rq') or role and (role == ('S',) or role[1] == 1):
            return True
        if d == 'J':
            return (role is not None or c == 'ro*') and x[1] == z[1]
        if role and num(d) and (d,)+role in uq:
            a, b = uq[(d,)+role]
            return post(a, x[1], b, z[1])
        return False

    def R(y, z):
        if y[0] == 'o':
            return z[0] == 'f'
        d = z[0]
        if slot(y):
            if slot(z):
                return False
            k, star = y[1], y[-1] == '*'
            if H(z):
                return star and z[1] == 'e' or k == 'end' and z[1] == 'e' or k == 'T*' or k in ('C0*', 'C*') and z[1:] == ('c', y[2])
            if d == 'f':
                return False
            if k == 'J*':
                return d in ('J', 'xq')
            if k in ('T*', 'C*'):
                return True
            if k == 'C0*':
                return d in ('rq', 'xq')
            return block(y, d, QW)
        if H(y):
            if H(z):
                return L(y, z)
            if slot(z):
                return rail(z, y)
            return d in {'d': ('r', 'y'), 'c': ('ro', 'r', 'y'), 'e': ('r', 'm', 'x', 'y', 'z')}[y[1]]
        if H(z):
            return False
        (al, sd), j = y
        if slot(z):
            return rail(z, (al, sd))
        if sd == 1 or d in ('f', 'r'):
            return True
        if d == 'J':
            return j == z[1]
        if num(d) and (d, al, sd) in ur:
            a, b = ur[d, al, sd]
            return post(a, j, b, z[1])
        return False
    def read(p):
        """Fixed for all puzzles."""
        x, y, z = u[p[0]], v[p[1]], w[p[2]]
        s = next((t for t in (x, y, z) if slot(t)), None)
        if s is None:
            hubs = [t for t in (x, y, z) if H(t)]
            if len(hubs) < 2:
                return 0                                     # all three on their rulers, or the handle
            p, q = hubs
            held = x if H(z) else z
            row = q[1] == 'e' and 3*p[2]+'dce'.index(p[1]) >= 3*q[2]+2
            return (q if row else p)[2]*h+held[1]
        k = s[1]
        b, r = {'P': (x, y), 'R': (z, y), 'Q': (z, x)}[s[0]]  # blocks and rails of this plate
        if b == ('f',) and not (k == 'H'):
            return 0
        if H(b):                                              # only on the first part of bar v
            return (b[2] if b[1] == 'e' and not (k == 'T*' and r[0] != 'x*') else s[2])*h+r[1]
        if H(r):
            return (r[2] if r[1] == 'e' and not (k == 'T' and b[0] != {'P': 'x', 'R': 'x', 'Q': 'xq'}[s[0]]) else s[2])*h+b[1]
        if k in ('T', 'C0', 'C'):
            return s[2]*h+b[1]
        if k in ('T*', 'C0*', 'C*', 'J*'):
            return s[2]*h+r[1]
        if k in 'JH':
            return s[4]*h+r[1]
        return None
    m = Three((u, v, w), P, Q, R, read)
    return m


if __name__ == '__main__':
    import random, time
    rng = random.Random(5)
    for h, A, M, N in [(1, 1, 1, 1), (2, 1, 1, 1), (1, 2, 1, 1), (2, 2, 1, 1), (1, 4, 1, 1), (3, 2, 1, 1), (2, 3, 1, 1), (2, 5, 1, 1), (5, 5, 1, 1), (3, 5, 2, 1), (3, 4, 1, 2), (1, 11, 2, 2), (2, 11, 2, 2)]:
        n, t = h*A, time.time()
        al = list(combinations(range(n), 2))
        todo = [[e for i, e in enumerate(al) if b >> i & 1] for b in range(1 << len(al))] if n <= 4 else \
            [[], al]+[[e for e in al if rng.random() < .5] for _ in range(3)]
        for E in todo:
            m = three(h, A, M, N, E)
            L, st = check(m, n, E)
        print(h, A, M, N, 'n', n, 'size', m.size, sum(m.size), 'poses', len(L), 'graphs', len(todo), round(time.time()-t, 1), flush=True)
