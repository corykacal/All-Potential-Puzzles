"""Reduced machine: the unsplit machine M of compact_compiler.md (with stored gate bits and
duplicates) with the data of every INACTIVE copy forgotten.  Writes nothing.

Justification (proved in REVIEW_R10.md, Lemma C): every clause that contains a data variable of
copy i also contains the literal (a_i = 0)  [checked syntactically below], and no legal cube with
a_i = 1 or free has a free data coordinate of copy i  [checked below: the copy's own clauses at
a_i = 1 have no two solutions at Hamming distance one].  Then collapsing, on the slice a_i = 0,
the data cube of copy i to a point is a homotopy equivalence, and cell legality is decided by
the actual clauses of M evaluated on the cube cell with the inactive data put at 0.
"""
import itertools as it
from R10_r10_lib import cnf_for_legality, normalize, cube_faces_of_set
from R10_r10_cw import betti_generic, collapse_generic, check_boundary_squared


def copy_data_vars(cp):
    return cp['y'] + cp['z'] + cp['y2'] + cp['z2'] + cp['g']


def check_guarded(clauses, lay):
    for cp in lay['cps']:
        D = set(copy_data_vars(cp))
        for cl in clauses:
            if any(v in D for v, _ in cl) and (cp['a'], 0) not in cl:
                return False
    return True


def own_solutions(L, cp):
    """All 0/1 assignments to the data of one copy satisfying every clause whose variables lie in
    data + {a}, with a = 1.  DFS with clause checks."""
    dv = copy_data_vars(cp)
    a = cp['a']
    S = set(dv) | {a}
    own = [cl for cl in L if all(v in S for v, _ in cl)]
    pos = {v: i for i, v in enumerate(dv)}
    checks = [[] for _ in dv]
    for cl in own:
        vs = [v for v, _ in cl if v != a]
        if not vs:
            continue
        checks[max(pos[v] for v in vs)].append(cl)
    assign = {a: 1}
    out = []

    def rec(i):
        if i == len(dv):
            out.append(tuple(assign[v] for v in dv))
            return
        for t in (0, 1):
            assign[dv[i]] = t
            if all(any(assign.get(u) == s for u, s in cl) for cl in checks[i]):
                rec(i + 1)
        del assign[dv[i]]
    rec(0)
    return dv, out


def locked(sols):
    S = set(sols)
    for s in sols:
        for k in range(len(s)):
            t = s[:k] + (1 - s[k],) + s[k + 1:]
            if t in S:
                return False
    return True


class Reduced:
    def __init__(self, clauses, lay, n):
        self.n, self.lay = n, lay
        self.L = cnf_for_legality(clauses)
        self.m = len(lay['cps'])
        self.guarded = check_guarded(self.L, lay)
        self.cand = []
        self.dvars = []
        ok = True
        for cp in lay['cps']:
            dv, sols = own_solutions(self.L, cp)
            self.dvars.append(dv)
            self.cand.append(sols)
            ok = ok and locked(sols)
        self.locked = ok
        N = max(v for cl in self.L for v, _ in cl) + 1
        self.N = N

    def legal(self, xf, states):
        """xf: tuple over n of 0/1/2; states: tuple per copy of None (inactive) or (t, beta_index)."""
        A = [0] * self.N
        for k, v in enumerate(self.lay['x']):
            A[v] = xf[k]
        for i, cp in enumerate(self.lay['cps']):
            st = states[i]
            if st is None:
                A[cp['a']] = 0
                continue
            A[cp['a']] = st[0]
            for v, b in zip(self.dvars[i], self.cand[i][st[1]]):
                A[v] = b
        return all(any(A[v] == s for v, s in cl) for cl in self.L)

    def cells(self, xfaces=None):
        n, m = self.n, self.m
        if xfaces is None:
            xfaces = list(it.product((0, 1, 2), repeat=n))
        out = []
        for pat in it.product((0, 1, 2), repeat=m):
            if 1 not in pat:
                continue            # all-zero corner would violate 'some copy active'
            T = [i for i in range(m) if pat[i]]
            for betas in it.product(*[range(len(self.cand[i])) for i in T]):
                st = [None] * m
                for i, b in zip(T, betas):
                    st[i] = (pat[i], b)
                st = tuple(st)
                # quick prune: check with x all free-agnostic later
                for xf in xfaces:
                    if self.legal(xf, st):
                        out.append((xf, st))
        return out

    def cells_fast(self):
        """Same set as cells(), with pruning by pairs of copies (containment) and x last."""
        n, m = self.n, self.m
        L = self.L
        lay = self.lay
        N = self.N
        out = []
        xfaces = list(it.product((0, 1, 2), repeat=n))
        xvars = set(lay['x'])
        nox = [cl for cl in L if not any(v in xvars for v, _ in cl)]
        withx = [cl for cl in L if any(v in xvars for v, _ in cl)]
        for pat in it.product((0, 1, 2), repeat=m):
            if 1 not in pat:
                continue
            T = [i for i in range(m) if pat[i]]
            A = [0] * N
            for i, cp in enumerate(lay['cps']):
                A[cp['a']] = pat[i]

            def rec(j, st):
                if j == len(T):
                    if not all(any(A[v] == s for v, s in cl) for cl in nox):
                        return
                    for xf in xfaces:
                        for k, v in enumerate(lay['x']):
                            A[v] = xf[k]
                        if all(any(A[v] == s for v, s in cl) for cl in withx):
                            out.append((xf, tuple(st)))
                    return
                i = T[j]
                for b, sol in enumerate(self.cand[i]):
                    for v, val in zip(self.dvars[i], sol):
                        A[v] = val
                    st[i] = (pat[i], b)
                    rec(j + 1, st)
                    st[i] = None
                for v in self.dvars[i]:
                    A[v] = 0
            rec(0, [None] * m)
        return out

    @staticmethod
    def facets(c):
        xf, st = c
        res = []
        j = 0
        for k, t in enumerate(xf):
            if t == 2:
                sg = 1 if j % 2 == 0 else -1
                res.append(((xf[:k] + (1,) + xf[k + 1:], st), sg))
                res.append(((xf[:k] + (0,) + xf[k + 1:], st), -sg))
                j += 1
        for i, s in enumerate(st):
            if s is not None and s[0] == 2:
                sg = 1 if j % 2 == 0 else -1
                res.append(((xf, st[:i] + ((1, s[1]),) + st[i + 1:]), sg))
                res.append(((xf, st[:i] + (None,) + st[i + 1:]), -sg))
                j += 1
        return res

    @staticmethod
    def dimf(c):
        xf, st = c
        return xf.count(2) + sum(1 for s in st if s is not None and s[0] == 2)


def xface_set(R, n):
    Fs = cube_faces_of_set(R, n)
    out = set()
    for fm, val in Fs:
        out.add(tuple(2 if fm >> k & 1 else (val >> k & 1) for k in range(n)))
    return out


def reading_fibres(cells, n):
    """Group reduced cells by their x-face; each group is the point fibre of the reading map
    over the relative interior of that face (a complex in the copy states only)."""
    fib = {}
    for xf, st in cells:
        fib.setdefault(xf, []).append(st)
    return fib


def fibre_facets(st):
    res = []
    j = 0
    for i, s in enumerate(st):
        if s is not None and s[0] == 2:
            sg = 1 if j % 2 == 0 else -1
            res.append((st[:i] + ((1, s[1]),) + st[i + 1:], sg))
            res.append((st[:i] + (None,) + st[i + 1:], -sg))
            j += 1
    return res


def fibre_dim(st):
    return sum(1 for s in st if s is not None and s[0] == 2)
