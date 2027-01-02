#!/usr/bin/env python3
"""Straight bars whose position space is a closed manifold.

A machine is a list of sizes (positions of each bar) and studs {(i, j): {(a, b), ...}} with i < j:
bar i at a and bar j at b may not happen together.  The space is the union of all unit cubes with legal corners.

    python -B lab/manifold_bars.py --ring 5          five bars in a ring, genus five
    python -B lab/manifold_bars.py --genus 2         five bars with five studs, genus two
    python -B lab/manifold_bars.py --dodecahedron    twelve bars, closed hyperbolic three-manifold
    python -B lab/manifold_bars.py --play 1521324354 can this play in the ring of five be shrunk?
"""
import argparse
from itertools import combinations, product

PRIME = 1000003


# ---------------------------------------------------------------- machines

def poses(sizes, studs):
    """All legal poses, by plain enumeration."""
    return [p for p in product(*map(range, sizes))
            if not any((p[i], p[j]) in bad for (i, j), bad in studs.items())]


def graph_machine(n, edges):
    """Three positions per bar; two bars not joined in the graph may not both be halfway."""
    joined = {frozenset(e) for e in edges}
    return [3] * n, {(i, j): {(1, 1)} for i, j in combinations(range(n), 2)
                     if frozenset((i, j)) not in joined}


def ring(n):
    return [(i, (i + 1) % n) for i in range(n)]


def octahedron(d=3):
    """Graph of the d-dimensional octahedron: everything is joined except opposite corners 2k, 2k+1."""
    return [(i, j) for i, j in combinations(range(2 * d), 2) if i // 2 != j // 2]


def icosahedron():
    """Faces of a dodecahedron, joined when they touch: 0 top, 1-5, 6-10, 11 bottom."""
    e = []
    for k in range(5):
        a, b = 1 + k, 1 + (k + 1) % 5
        c, d = 6 + k, 6 + (k + 1) % 5
        e += [(0, a), (a, b), (11, c), (c, d), (a, c), (b, c)]
    return e


def genus_machine(g):
    """Five straight bars whose space is the closed orientable surface of genus g >= 2."""
    if g < 2:
        raise ValueError('g must be at least two')
    holes = g - 1
    centres = [0] if holes % 2 else []
    place = 4 if holes % 2 else 2
    for _ in range(holes // 2):
        centres.append(place)
        place += 4
    m = centres[-1] + 2
    near = {c + d for c in centres for d in (-1, 0, 1)}
    studs = {(0, 2): {(1, z) for z in range(1, m)},
             (1, 3): {(1, 1)},
             (1, 2): {(0, c) for c in centres},
             (1, 4): {(2, 1)},
             (2, 4): {(z, 1) for z in range(m + 1) if z not in near}}
    return [3, 3, m + 1, 3, 3], studs


def grid_machine(k, l):
    """Five bars, two of them long: genus 1 + 4kl with 4k+1 and 4l+1 positions on the long bars."""
    m, n = 4 * k, 4 * l
    C, D = range(2, m, 4), range(2, n, 4)
    return [3, n + 1, m + 1, 3, 3], {
        (0, 2): {(1, z) for z in range(1, m)},
        (1, 3): {(y, 1) for y in range(1, n)},
        (1, 2): {(d, c) for c in C for d in D},
        (1, 4): {(y, 1) for y in range(0, n + 1, 4)},
        (2, 4): {(z, 1) for z in range(0, m + 1, 4)}}


# five bars with three positions and five studs each (numbering from zero)
SMALL = {
    2: {(0, 2): {(1, 1)}, (1, 3): {(1, 1)}, (1, 2): {(0, 0)}, (1, 4): {(2, 1)}, (2, 4): {(2, 1)}},
    3: {(0, 2): {(1, 2)}, (0, 3): {(1, 1)}, (1, 2): {(1, 0)}, (1, 3): {(1, 1)}, (2, 4): {(1, 1)}},
    5: graph_machine(5, ring(5))[1],
}


# genus four: two bars with four positions, three with three
GENUS_FOUR = [4, 4, 3, 3, 3], {
    (0, 1): {(0, 0), (3, 2), (3, 3)}, (0, 2): {(1, 1)}, (0, 3): {(0, 1)}, (0, 4): {(2, 1)},
    (1, 2): {(0, 1)}, (1, 3): {(1, 1), (2, 1)}, (1, 4): {(2, 1)}}


# ---------------------------------------------------------------- the cube complex of a set of poses

def move(p, i, d):
    return p[:i] + (p[i] + d,) + p[i + 1:]


def cubes(P):
    """Lists of cubes by dimension; a cube is (lowest corner, directions)."""
    P = set(P)
    n = len(next(iter(P)))
    level = [(p, ()) for p in P]
    out = [level]
    have = set(level)
    while level:
        nxt = []
        for p, t in level:
            for i in range(t[-1] + 1 if t else 0, n):
                q = move(p, i, 1)
                if q in P and (q, t) in have:
                    nxt.append((p, t + (i,)))
        # (p, t+i) needs the faces (p, t) and (p+i, t): together these contain all corners
        have = set(nxt)
        level = nxt
        if level:
            out.append(level)
    return out


def euler(P):
    return sum((-1) ** k * len(c) for k, c in enumerate(cubes(P)))


def components(P):
    P = set(P)
    out = []
    while P:
        todo = [P.pop()]
        comp = list(todo)
        while todo:
            p = todo.pop()
            for i in range(len(p)):
                for d in (1, -1):
                    q = move(p, i, d)
                    if q in P:
                        P.remove(q)
                        todo.append(q)
                        comp.append(q)
        out.append(comp)
    return out


def link(P, p):
    """Neighbour lists of the single steps at p; two steps are joined when they span a legal square."""
    steps = [(i, d) for i in range(len(p)) for d in (1, -1) if move(p, i, d) in P]
    return {s: {t for t in steps if t[0] != s[0] and move(move(p, *s), *t) in P} for s in steps}


def sphere_dimension(adj):
    """Dimension of the clique complex of adj when it is a sphere of dimension at most two, else None.

    Dimension one: a single cycle of length at least four.  Dimension two: connected, every vertex link
    a single cycle, Euler characteristic two (a closed surface with that number is the sphere)."""
    def connected(vs):
        vs = set(vs)
        todo = [vs.pop()]
        while todo:
            x = todo.pop()
            new = adj[x] & vs
            vs -= new
            todo += new
        return not vs

    def circle(vs):
        return len(vs) >= 4 and all(len(adj[v] & vs) == 2 for v in vs) and connected(vs)

    V = set(adj)
    if len(V) == 2 and not any(adj.values()):
        return 0
    if not V:
        return -1
    if circle(V):
        return 1
    if not connected(V) or not all(circle(adj[v]) for v in V):
        return None
    e = sum(map(len, adj.values())) // 2
    t = sum(len(adj[a] & adj[b]) for a in V for b in adj[a]) // 6
    return 2 if len(V) - e + t == 2 else None


def rank(columns, p):
    """Rank of a sparse matrix over the field with p elements; columns are dicts row -> value."""
    pivots = {}
    r = 0
    for col in columns:
        col = {k: v % p for k, v in col.items() if v % p}
        while col:
            k = max(col)
            if k not in pivots:
                inv = pow(col[k], -1, p)
                pivots[k] = {a: v * inv % p for a, v in col.items()}
                r += 1
                break
            c = col[k]
            for a, v in pivots[k].items():
                w = (col.get(a, 0) - c * v) % p
                if w:
                    col[a] = w
                else:
                    col.pop(a, None)
    return r


def betti(P, p=2):
    """Betti numbers of the cube complex over the field with p elements."""
    C = cubes(P)
    ranks = [0]
    for k in range(1, len(C)):
        index = {c: a for a, c in enumerate(C[k - 1])}
        cols = []
        for q, t in C[k]:
            col = {}
            for a, i in enumerate(t):
                s = (-1) ** a
                rest = t[:a] + t[a + 1:]
                col[index[move(q, i, 1), rest]] = s
                col[index[q, rest]] = -s
            cols.append(col)
        ranks.append(rank(cols, p))
    ranks.append(0)
    return [len(C[k]) - ranks[k] - ranks[k + 1] for k in range(len(C))]


# ---------------------------------------------------------------- formulas

def cliques(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    out = [[()]]
    while out[-1]:
        out.append([c + (v,) for c in out[-1] for v in range(c[-1] + 1 if c else 0, n)
                    if all(v in adj[x] for x in c)])
    return out[:-1]


def pose_count(n, edges):
    return sum(len(c) * 2 ** (n - k) for k, c in enumerate(cliques(n, edges)))


def graph_euler(n, edges):
    """Cubes of side two: a clique of k bars moves, the other bars rest at an end."""
    return sum((-1) ** k * len(c) * 2 ** (n - k) for k, c in enumerate(cliques(n, edges)))


def hochster(n, edges, p=2):
    """Betti numbers of the graph machine: b_k is the sum over all sets J of bars of the reduced
    Betti number b_(k-1) of the clique complex on J.  No pose is looked at."""
    K = cliques(n, edges)
    total = [0] * len(K)
    for J in product((0, 1), repeat=n):
        L = [[c for c in level if all(J[v] for v in c)] for level in K]
        while L and not L[-1]:
            L.pop()
        ranks = [0]
        for k in range(1, len(L)):
            index = {c: a for a, c in enumerate(L[k - 1])}
            ranks.append(rank([{index[c[:a] + c[a + 1:]]: (-1) ** a for a in range(k)} for c in L[k]], p))
        ranks.append(0)
        for k in range(len(L)):
            total[k] += len(L[k]) - ranks[k] - ranks[k + 1]
    return total


# ---------------------------------------------------------------- holes: the top homology of 2d bars

def holes(size_a, size_b, bad):
    """Bounded pieces of the forbidden region of one flat rule.  Studs at king distance one belong together;
    a piece that leaves the travel range is unbounded and is dropped.  Returns bounding boxes."""
    bad = set(bad)
    out = []
    while bad:
        todo = [bad.pop()]
        comp = list(todo)
        while todo:
            a, b = todo.pop()
            for c in product((a - 1, a, a + 1), (b - 1, b, b + 1)):
                if c in bad:
                    bad.remove(c)
                    todo.append(c)
                    comp.append(c)
        A = [c[0] for c in comp]
        B = [c[1] for c in comp]
        if min(A) > 0 and min(B) > 0 and max(A) < size_a - 1 and max(B) < size_b - 1:
            out.append(((min(A), max(A)), (min(B), max(B))))
    return out


def matchings(items):
    if not items:
        yield []
        return
    a = items[0]
    for k in range(1, len(items)):
        for rest in matchings(items[1:k] + items[k + 1:]):
            yield [(a, items[k])] + rest


def independent_tori(sizes, studs):
    """Number of ways to split 2d bars into pairs and choose one hole for each pair so that bars of different
    pairs never meet a stud while each pair walks around its hole."""
    n = len(sizes)
    H = {(i, j): holes(sizes[i], sizes[j], studs.get((i, j), ())) for i, j in combinations(range(n), 2)}
    count = 0
    for M in matchings(list(range(n))):
        for choice in product(*(H[e] for e in M)):
            span = {}
            for (i, j), (A, B) in zip(M, choice):
                span[i], span[j] = A, B
            pair_of = {v: k for k, e in enumerate(M) for v in e}
            if all(not any(span[i][0] - 1 <= a <= span[i][1] + 1 and span[j][0] - 1 <= b <= span[j][1] + 1
                           for a, b in studs.get((i, j), ()))
                   for i, j in combinations(range(n), 2) if pair_of[i] != pair_of[j]):
                count += 1
    return count


# ---------------------------------------------------------------- plays

def reduce_play(word, joined):
    """Cancel equal flips that can be brought together by exchanging neighbouring flips of joined bars.
    The result is empty exactly when the play can be shrunk (word problem of a right-angled Coxeter group)."""
    w = []
    for a in word:
        k = len(w) - 1
        while k >= 0 and w[k] != a and frozenset((w[k], a)) in joined:
            k -= 1
        if k >= 0 and w[k] == a:
            w.pop(k)
        else:
            w.append(a)
    return w


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--ring', type=int)
    ap.add_argument('--genus', type=int)
    ap.add_argument('--dodecahedron', action='store_true')
    ap.add_argument('--play')
    a = ap.parse_args()
    if a.ring or a.genus:
        sizes, studs = graph_machine(a.ring, ring(a.ring)) if a.ring else genus_machine(a.genus)
        P = poses(sizes, studs)
        b = betti(P)
        print('positions per bar', sizes)
        for (i, j), bad in sorted(studs.items()):
            print('bars %d and %d: not together at' % (i + 1, j + 1), sorted(bad))
        print(len(P), 'poses, Euler characteristic', euler(P), ', Betti numbers', b, ', genus', b[1] // 2)
    if a.dodecahedron:
        e = icosahedron()
        print(pose_count(12, e), 'poses, Betti numbers', hochster(12, e))
    if a.play:
        joined = {frozenset((i + 1, (i + 1) % 5 + 1)) for i in range(5)}
        r = reduce_play([int(c) for c in a.play], joined)
        print('shrinks to nothing' if not r else 'cannot be shrunk below ' + ''.join(map(str, r)))


if __name__ == '__main__':
    main()
