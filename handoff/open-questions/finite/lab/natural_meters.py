"""Which settings can be compared when only maps on homology must agree?

A complex on n labels is an integer. Bit f-1 is on when the nonempty set of
labels with binary digits f belongs to the complex. If every limit for K is at
most the limit for L, the maps on homology from the subcomplexes of K to the
complexes above L factor through one linear map from H(K) to H(L). This module
decides for each pair whether such a map exists, lists the extreme pairs for
which it does not, and finds the fewest monotone readings excluding them.

    python -B lab/natural_meters.py 3
    python -B lab/natural_meters.py 4 --prime 3
"""
import argparse
from functools import lru_cache


def labels(f):
    return [i for i in range(f.bit_length()) if f >> i & 1]


def has(K, f):
    return K >> (f - 1) & 1


def inside(K, L):
    return K & ~L == 0


def complexes(n):
    """All downward closed families of nonempty subsets, by size."""
    out = [0]
    for f in sorted(range(1, 1 << n), key=lambda f: (bin(f).count("1"), f)):
        rim = sum(1 << ((f ^ 1 << i) - 1) for i in labels(f) if f != 1 << i)
        out += [K | 1 << (f - 1) for K in out if rim & ~K == 0]
    return sorted(out, key=lambda K: (bin(K).count("1"), K))


def name(K, n):
    """Largest members, labels written from 1."""
    fs = [f for f in range(1, 1 << n) if has(K, f)]
    top = [f for f in fs if not any(g != f and g & f == f for g in fs)]
    return "{" + ",".join("".join(str(i + 1) for i in labels(f)) for f in top) + "}"


class Homology:
    """Reduced homology in degrees zero and higher modulo a prime."""

    def __init__(self, n, p=2):
        self.n, self.p = n, p
        self.basis = lru_cache(None)(self.basis)
        self.map = lru_cache(None)(self.map)

    def boundary(self, f):
        if f & (f - 1) == 0:
            return {0: 1}
        return {f ^ 1 << i: (1 if k % 2 == 0 else self.p - 1) for k, i in enumerate(labels(f))}

    def add(self, x, y, c):
        z = dict(x)
        for k, v in y.items():
            v = (z.get(k, 0) + c * v) % self.p
            if v:
                z[k] = v
            else:
                z.pop(k, None)
        return z

    def reduce(self, pivots, v, t):
        while v:
            h = max(v)
            if h not in pivots:
                break
            w, s = pivots[h]
            c = -v[h] * pow(w[h], -1, self.p) % self.p
            v, t = self.add(v, w, c), self.add(t, s, c)
        return v, t

    def basis(self, K, d):
        """Cycles forming a basis in degree d, and a table for coordinates."""
        faces = [f for f in range(1, 1 << self.n) if has(K, f)]
        rows, cycles, table, out = {}, [], {}, []
        for f in faces:
            if bin(f).count("1") == d + 1:
                v, t = self.reduce(rows, self.boundary(f), {f: 1})
                if v:
                    rows[max(v)] = (v, t)
                else:
                    cycles.append(t)
        for f in faces:
            if bin(f).count("1") == d + 2:
                v, _ = self.reduce(table, self.boundary(f), {})
                if v:
                    table[max(v)] = (v, {})
        for z in cycles:
            v, t = self.reduce(table, z, {})
            if v:
                table[max(v)] = (v, self.add(t, {len(out): 1}, 1))
                out.append(z)
        return out, table

    def map(self, K, L, d):
        """Columns of the map from K to a larger complex L."""
        table, cols = self.basis(L, d)[1], []
        for z in self.basis(K, d)[0]:
            v, t = self.reduce(table, z, {})
            assert not v
            cols.append({k: -x % self.p for k, x in t.items()})
        return cols

    def solvable(self, equations):
        pivots = {}
        for e in equations:
            while True:
                keys = [k for k in e if k is not None]
                if not keys:
                    if e:
                        return False
                    break
                h = max(keys)
                if h not in pivots:
                    pivots[h] = e
                    break
                e = self.add(e, pivots[h], -e[h] * pow(pivots[h][h], -1, self.p) % self.p)
        return True

    def comparable(self, K, L, all_complexes):
        """Is there one linear map from K to L agreeing with all inclusions?"""
        if inside(K, L):
            return True
        for d in range(self.n - 1):
            equations = []
            for A in all_complexes:
                if not inside(A, K) or not self.basis(A, d)[0]:
                    continue
                B = A | L
                size = len(self.basis(B, d)[0])
                if not size:
                    continue
                into, out, direct = self.map(A, K, d), self.map(L, B, d), self.map(A, B, d)
                for x, t in zip(into, direct):
                    for r in range(size):
                        e = {None: -t[r] % self.p} if t.get(r) else {}
                        for c, a in x.items():
                            for q, col in enumerate(out):
                                if r in col:
                                    e = self.add(e, {(q, c): 1}, a * col[r])
                        if e:
                            equations.append(e)
            if not self.solvable(equations):
                return False
        return True


def excluded(n, p=2):
    """All pairs (K, L) for which K cannot be placed at or below L."""
    cs, h = complexes(n), Homology(n, p)
    return {(K, L) for K in cs for L in cs if not h.comparable(K, L, cs)}


def extreme(n, pairs):
    """Pairs with K least and L greatest. The others follow from them."""
    cs = set(complexes(n))
    bits = [1 << i for i in range((1 << n) - 1)]
    return sorted((K, L) for K, L in pairs
                  if not any(K & b and K ^ b in cs and (K ^ b, L) in pairs for b in bits)
                  and not any(not L & b and L | b in cs and (K, L | b) in pairs for b in bits))


def assign(pairs, k):
    """Split pairs among k monotone readings, or return None.

    One reading can have L strictly below K for a whole set of pairs exactly
    when there is no cycle of pairs in which each K lies in the next L.
    """
    m = len(pairs)
    arc = [[j for j in range(m) if j != i and inside(pairs[i][0], pairs[j][1])] for i in range(m)]
    back = [[j for j in range(m) if i in set(arc[j])] for i in range(m)]
    color = [None] * m

    def free(i, c):
        stack, seen = [i], {i}
        while stack:
            for j in arc[stack.pop()]:
                if j == i:
                    return False
                if color[j] == c and j not in seen:
                    if i in arc[j]:
                        return False
                    seen.add(j)
                    stack.append(j)
        return True

    def search(left, used):
        if not left:
            return True
        best = None
        for i in left:
            options = [c for c in range(min(k, used + 1)) if free(i, c)]
            rank = (len(options), -len(arc[i]) - len(back[i]))
            if best is None or rank < best[0]:
                best = (rank, i, options)
            if not options:
                return False
        _, i, options = best
        for c in options:
            color[i] = c
            if search(left - {i}, max(used, c + 1)):
                return True
            color[i] = None
        return False

    return list(color) if search(frozenset(range(m)), 0) else None


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("labels", type=int, choices=[2, 3, 4])
    parser.add_argument("--prime", type=int, default=2)
    args = parser.parse_args()
    n = args.labels
    cs = complexes(n)
    bad = excluded(n, args.prime)
    top = extreme(n, bad)
    print(len(cs), "complexes,", len(bad), "of", len(cs) ** 2, "ordered pairs excluded,", len(top), "extreme")
    for K, L in top:
        print("  ", name(K, n), "is never below", name(L, n))
    k = 1
    while assign(top, k) is None:
        k += 1
    print("fewest readings that exclude them all:", k)


if __name__ == "__main__":
    main()
