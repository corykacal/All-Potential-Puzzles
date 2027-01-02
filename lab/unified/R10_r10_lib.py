"""R10 referee library (independent of the author's scripts). Writes nothing.

Rebuilds the machine of research/universal/compact_compiler.md as an explicit CNF, with stored gate bits,
duplicates, activity bits, containment clauses and clause splitting, and computes the cubical complex
X(phi) = all closed faces of the Boolean cube whose every corner satisfies phi.

Homology: elementary collapses first (they preserve homotopy type), then exact ranks of the
remaining boundary matrices over GF(2) and over Q (Fractions).

A literal is (v, s): true iff variable v has value s.  A face is (fm, val): fm = mask of free
coordinates, val = values of the fixed coordinates (bits of val inside fm are 0).
"""
import itertools as it
import random
from fractions import Fraction


# ------------------------------------------------------------------ clauses
def normalize(cl):
    """Merge repeated literals; return None for a tautology (v and not v)."""
    d = {}
    for v, s in cl:
        if d.get(v, s) != s:
            return None
        d[v] = s
    return tuple(sorted(d.items()))


def split_clauses(clauses, nvars, normalize_first=True, order="given", rng=None):
    """Lemma 1 splitting: (l1 ... lk) -> (l1 l2 u) (-u l3 ... lk), fresh u each time.
    normalize_first=False splits the raw literal list (repeats and tautologies kept)."""
    out = []
    for cl in clauses:
        if normalize_first:
            c = normalize(cl)
            if c is None:
                continue
            c = list(c)
        else:
            c = list(cl)
        if order == "reversed":
            c = c[::-1]
        elif order == "random":
            rng.shuffle(c)
        while len(c) > 3:
            u = nvars
            nvars += 1
            out.append(c[:2] + [(u, 1)])
            c = [(u, 0)] + c[2:]
        out.append(c)
    return out, nvars


def cnf_for_legality(clauses):
    """Normalized clause list used to test faces (tautologies dropped)."""
    out = set()
    for cl in clauses:
        c = normalize(cl)
        if c is not None:
            out.add(c)
    return sorted(out)


def evaluate(clauses, assign):
    return all(any(assign[v] == s for v, s in cl) for cl in clauses)


# ------------------------------------------------------------------ circuits
# A gate is (tt, u, w): output = tt[2*val(u) + val(w)].  Wires: ('y',k) ('z',k) ('g',j) ('c',b).
def eval_circuit(gates, out, y, z):
    g = []

    def val(w):
        t, k = w
        return {'y': lambda: y[k], 'z': lambda: z[k], 'g': lambda: g[k], 'c': lambda: k}[t]()
    for tt, u, w in gates:
        g.append(tt[2 * val(u) + val(w)])
    return val(out), g


AND = (0, 0, 0, 1)
OR = (0, 1, 1, 1)
NAND = (1, 1, 1, 0)
NOR = (1, 0, 0, 0)
XOR = (0, 1, 1, 0)
XNOR = (1, 0, 0, 1)
ANDN = (0, 0, 1, 0)     # u and not w
NOTU = (1, 1, 0, 0)     # not u (ignores w)


class Circuit:
    """Tiny builder for 2-input circuits over wires y_k, z_k."""

    def __init__(self):
        self.gates = []

    def g(self, tt, u, w):
        self.gates.append((tt, u, w))
        return ('g', len(self.gates) - 1)

    def and_all(self, wires, nasty=False):
        if not wires:
            return self.g(OR, ('c', 1), ('c', 0))          # constant 1 computed by a gate
        acc = wires[0]
        for w in wires[1:]:
            acc = self.g(AND, acc, w)
        if nasty:                                        # repeated-input gates
            acc = self.g(AND, acc, acc)
            acc = self.g(NAND, acc, acc)
            acc = self.g(NAND, acc, acc)
        return acc


def face_circuit(R, n, maxdim=None, nasty=False):
    """Circuit D(y,z) = 1 iff every corner of [y,z] is in R (and dim <= maxdim), assuming y <= z."""
    c = Circuit()
    terms = []
    for v in it.product((0, 1), repeat=n):
        if v in R:
            continue
        # v in [y,z]  <=>  and_k (v_k ? z_k : not y_k);  we need NOT of that
        lits = []
        for k in range(n):
            lits.append(('z', k) if v[k] else c.g(NOTU, ('y', k), ('y', k)))
        t = c.and_all(lits)
        terms.append(c.g(NAND, t, t))
    if maxdim is not None and maxdim < n:
        # free_k = z_k and not y_k ; require sum free <= maxdim (only maxdim in {0,1} used here)
        fr = [c.g(ANDN, ('z', k), ('y', k)) for k in range(n)]
        if maxdim == 0:
            for f in fr:
                terms.append(c.g(NOTU, f, f))
        elif maxdim == 1:
            for i in range(n):
                for j in range(i + 1, n):
                    terms.append(c.g(NAND, fr[i], fr[j]))
        else:
            raise ValueError
    out = c.and_all(terms, nasty=nasty)
    return c.gates, out


def theorem1_circuit(R, n):
    """D(y,z) = C(y) and C(z) and 'at most one free coordinate' (Theorem 1), y <= z assumed.
    C is a DNF-free 'not a forbidden point' circuit built twice, once on y and once on z."""
    c = Circuit()
    terms = []
    for side in ('y', 'z'):
        for v in it.product((0, 1), repeat=n):
            if v in R:
                continue
            lits = [(side, k) if v[k] else c.g(NOTU, (side, k), (side, k)) for k in range(n)]
            t = c.and_all(lits)
            terms.append(c.g(NAND, t, t))
    fr = [c.g(ANDN, ('z', k), ('y', k)) for k in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            terms.append(c.g(NAND, fr[i], fr[j]))
    out = c.and_all(terms)
    return c.gates, out


# ------------------------------------------------------------------ the machine
def build_machine(n, m, gates, out, enc="tt"):
    """Unsplit machine M of compact_compiler.md.  Returns (clauses, nvars, layout)."""
    names = []

    def new(nm):
        names.append(nm)
        return len(names) - 1
    x = [new(('x', k)) for k in range(n)]
    cps = []
    for i in range(m):
        a = new(('a', i))
        y = [new(('y', i, k)) for k in range(n)]
        z = [new(('z', i, k)) for k in range(n)]
        y2 = [new(('y2', i, k)) for k in range(n)]
        z2 = [new(('z2', i, k)) for k in range(n)]
        g = [new(('g', i, j)) for j in range(len(gates))]
        cps.append(dict(a=a, y=y, z=z, y2=y2, z2=z2, g=g))
    C = [[(cp['a'], 1) for cp in cps]]                       # at least one copy active
    for cp in cps:
        na = (cp['a'], 0)
        for k in range(n):
            for p, q in ((cp['y'], cp['y2']), (cp['z'], cp['z2'])):    # duplicates agree
                C += [[na, (p[k], 0), (q[k], 1)], [na, (p[k], 1), (q[k], 0)]]
            C += [[na, (cp['y'][k], 0), (cp['z'][k], 1)],              # y <= z
                  [na, (cp['y'][k], 0), (x[k], 1)],                   # y <= x
                  [na, (x[k], 0), (cp['z'][k], 1)]]                   # x <= z

        def wire(w):
            t, k = w
            return ('c', k) if t == 'c' else cp[t][k]
        for j, (tt, u, w) in enumerate(gates):
            gv = cp['g'][j]
            cl_list = []
            for p in (0, 1):
                for q in (0, 1):
                    lits, sat = [na], False
                    for ww, val in ((wire(u), p), (wire(w), q)):
                        if isinstance(ww, tuple):            # constant wire
                            if ww[1] != val:
                                sat = True
                        else:
                            lits.append((ww, 1 - val))
                    if not sat:
                        cl_list.append(lits + [(gv, tt[2 * p + q])])
            if enc == "merge":
                cl_list = merge_resolvents(cl_list)
            C += cl_list
        o = wire(out)
        if isinstance(o, tuple):
            if o[1] == 0:
                C.append([na])
        else:
            C.append([na, (o, 1)])
    for i, j in it.combinations(range(m), 2):                  # [y^i,z^i] inside [y^j,z^j]
        ci, cj = cps[i], cps[j]
        for k in range(n):
            C += [[(ci['a'], 0), (cj['a'], 0), (cj['y'][k], 0), (ci['y'][k], 1)],
                  [(ci['a'], 0), (cj['a'], 0), (ci['z'][k], 0), (cj['z'][k], 1)]]
    return C, len(names), dict(x=x, cps=cps, names=names)


def merge_resolvents(cls):
    """Merge clause pairs (A,l),(A,-l) into A (keeps equivalence), drop subsumed clauses."""
    S = {frozenset(normalize(c) or ()) for c in cls if normalize(c) is not None}
    changed = True
    while changed:
        changed = False
        for c1, c2 in it.combinations(list(S), 2):
            d = c1 ^ c2
            if len(d) == 2:
                (v1, s1), (v2, s2) = sorted(d)
                if v1 == v2 and s1 != s2:
                    S.add(c1 & c2)
                    changed = True
        S = {c for c in S if not any(o < c for o in S)}
    return [sorted(c) for c in S]


# ------------------------------------------------------------------ face enumeration
def var_order(clauses, N, first):
    """Static order: 'first' variables in the given order, then others, with each later variable
    placed as soon as possible (greedy by clause completion)."""
    order, placed = [], set()
    for v in first:
        order.append(v); placed.add(v)
    nb = {v: set() for v in range(N)}
    for cl in clauses:
        vs = [v for v, _ in cl]
        for v in vs:
            nb[v].update(vs)
    rest = [v for v in range(N) if v not in placed]
    while rest:
        # choose the variable with most placed neighbours (ties: smallest id)
        best = max(rest, key=lambda v: (len(nb[v] & placed) - 0.01 * len(nb[v] - placed), -v))
        order.append(best); placed.add(best); rest.remove(best)
    return order


def legal_faces(clauses, N, order=None, forced=None, limit=None):
    """All legal faces of X(phi).  forced: dict var -> 0/1/2 (2 = free) fixed in advance.
    clauses must be normalized (no repeated variables)."""
    if order is None:
        order = list(range(N))
    pos = {v: i for i, v in enumerate(order)}
    checks = [[] for _ in range(N)]
    for cl in clauses:
        if not cl:
            return []
        last = max(pos[v] for v, _ in cl)
        checks[last].append(cl)
    forced = forced or {}
    assign = [None] * N
    out = []
    choices = [(forced[v],) if v in forced else (0, 1, 2) for v in order]

    def rec(i, fm, val):
        if i == N:
            out.append((fm, val))
            if limit and len(out) > limit:
                raise OverflowError
            return
        v = order[i]
        b = 1 << v
        for t in choices[i]:
            assign[v] = t
            if all(any(assign[u] == s for u, s in cl) for cl in checks[i]):
                if t == 2:
                    rec(i + 1, fm | b, val)
                else:
                    rec(i + 1, fm, val | (b if t else 0))
        assign[v] = None
    import sys
    sys.setrecursionlimit(10000)
    rec(0, 0, 0)
    return out


def cube_faces_of_set(R, n):
    """X(R) for a set R of 0/1 tuples of length n (bit k of a vertex = coordinate k)."""
    Rm = {sum(b << k for k, b in enumerate(v)) for v in R}
    out = []
    for F in it.product((0, 1, 2), repeat=n):
        fm = sum(1 << k for k in range(n) if F[k] == 2)
        val = sum(1 << k for k in range(n) if F[k] == 1)
        if all((val | sub) in Rm for sub in submasks(fm)):
            out.append((fm, val))
    return out


def submasks(fm):
    s = fm
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & fm


# ------------------------------------------------------------------ homology
def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b


def facets(c):
    fm, val = c
    out = []
    for j, b in enumerate(bits(fm)):
        sg = 1 if j % 2 == 0 else -1
        out.append(((fm ^ b, val | b), sg))
        out.append(((fm ^ b, val), -sg))
    return out


def collapse(cells, N):
    """Greedy elementary collapses.  Returns the surviving cells (same homotopy type)."""
    alive = set(cells)
    full = (1 << N) - 1

    def cofacets(c):
        fm, val = c
        free = full & ~fm
        res = []
        for b in bits(free):
            t = (fm | b, val & ~b)
            if t in alive:
                res.append(t)
        return res
    coc = {c: len(cofacets(c)) for c in alive}
    stack = [c for c in alive if coc[c] == 1]
    while stack:
        s = stack.pop()
        if s not in alive or coc[s] != 1:
            continue
        cf = cofacets(s)
        if len(cf) != 1:
            continue
        t = cf[0]
        if coc[t] != 0:
            continue
        alive.discard(s)
        alive.discard(t)
        for f, _ in facets(t):
            if f in alive:
                coc[f] -= 1
                if coc[f] == 1:
                    stack.append(f)
                elif coc[f] == 0:
                    for g, _ in facets(f):
                        if g in alive and coc[g] == 1:
                            stack.append(g)
        for f, _ in facets(s):
            if f in alive:
                coc[f] -= 1
                if coc[f] == 1:
                    stack.append(f)
                elif coc[f] == 0:
                    for g, _ in facets(f):
                        if g in alive and coc[g] == 1:
                            stack.append(g)
    return alive


def dim(c):
    return bin(c[0]).count("1")


def rank_gf2(rows):
    piv = {}
    r = 0
    for row in rows:
        while row:
            h = row.bit_length()
            if h not in piv:
                piv[h] = row
                r += 1
                break
            row ^= piv[h]
    return r


def rank_q(rows):
    """Exact rank over Q of sparse rows given as dicts col -> int."""
    piv = {}          # col -> normalized row (dict, leading coefficient 1 at col)
    r = 0
    for row in rows:
        row = {k: Fraction(v) for k, v in row.items() if v}
        while row:
            c = max(row)
            if c in piv:
                f = row[c]
                for k, v in piv[c].items():
                    nv = row.get(k, 0) - f * v
                    if nv:
                        row[k] = nv
                    else:
                        row.pop(k, None)
            else:
                lead = row[c]
                piv[c] = {k: v / lead for k, v in row.items()}
                r += 1
                break
    return r


def betti(cells, do_collapse=True, N=None, exact_limit=20000):
    """Betti numbers over GF(2) and over Q.  Returns (b2, bq, ncore)."""
    if do_collapse:
        cells = collapse(cells, N)
    cells = list(cells)
    if not cells:
        return [], [], 0
    D = max(dim(c) for c in cells)
    lev = [[c for c in cells if dim(c) == d] for d in range(D + 1)]
    idx = [{c: i for i, c in enumerate(l)} for l in lev]
    r2 = [0] * (D + 2)
    rq = [0] * (D + 2)
    for d in range(1, D + 1):
        rows2, rowsq = [], []
        for c in lev[d]:
            m2, mq = 0, {}
            for f, s in facets(c):
                i = idx[d - 1][f]
                m2 ^= 1 << i
                mq[i] = mq.get(i, 0) + s
            rows2.append(m2)
            rowsq.append(mq)
        r2[d] = rank_gf2(rows2)
        rq[d] = rank_q(rowsq) if len(rowsq) <= exact_limit else None
    b2 = [len(lev[d]) - r2[d] - r2[d + 1] for d in range(D + 1)]
    bq = [len(lev[d]) - rq[d] - rq[d + 1] if rq[d] is not None and rq[d + 1] is not None else None
          for d in range(D + 1)]
    trim = lambda b: b[:max([i + 1 for i, v in enumerate(b) if v != 0] or [1])]
    return trim(b2), trim(bq), len(cells)
