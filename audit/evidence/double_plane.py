"""research/spaces/double_plane.md: exhaustive check of the 19 triangle and 27 edge minimum for (Z/2)^2 in H1.

A published upper bound says 18 triangles suffice for Z/2*Z/2 (arXiv 1501.01173, Example 1). Its
abelianization is (Z/2)^2, so this search would have to meet such a complex. It finds none.

Why the search is finite. (Z/2)^2 in H1 means two even Smith factors, so rank_Q - rank_F2 >= 2 for
the triangle boundaries. A maximal set of rationally independent triangles keeps rank_Q and cannot
raise rank_F2, so it still carries two independent mod 2 cycles. Let a <= b <= c be the sizes of
the three nonzero cycles they span. Each triangle of the union lies in exactly two of them, so
a+b+c = 2f. Step 1 lists all rationally independent cycles of at most 14 triangles by closing odd
edges outward from one triangle. The smallest has 10, so none of these splits in two and none is
missed, and f <= 19 gives a+2b <= 38 and b <= 14. Step 2 glues each admissible pair along every
partial matching of vertices. Nothing is assumed about the number of vertices or connectedness,
and the note's polygon argument is not used.

Edges. Suppose at most 26 edges. Every edge of the union above meets two or more of its triangles and
each component has f <= e-v+1, so e >= 3(v-1), v >= 6 and e >= 15. Hence one component, with f <= 19
if v >= 8 and f <= 15 if v <= 7. Step 2 leaves only a complex with 27 edges, a contradiction.

Runs in under a minute on one core."""
from collections import Counter
from itertools import combinations, permutations

P = 65521  # prime above 3**(19/2), which bounds every minor used, so rank mod P is the rational rank


def boundary(t):
    a, b, c = t
    return {(a, b): 1, (b, c): 1, (a, c): -1}


def residue(basis, column, p):
    """The column reduced mod p by the basis, scaled to 1 at its pivot. None if dependent."""
    v = {e: x % p for e, x in column.items()}
    for pivot, w in basis:
        x = v.get(pivot, 0)
        if x:
            for e, y in w.items():
                v[e] = (v.get(e, 0) - x * y) % p
    v = {e: x for e, x in v.items() if x}
    if not v:
        return None
    pivot = min(v)
    scale = pow(v[pivot], -1, p)
    return pivot, {e: x * scale % p for e, x in v.items()}


def rank(columns, p):
    basis = []
    for column in columns:
        row = residue(basis, column, p)
        if row:
            basis.append(row)
    return len(basis)


def twos(columns):
    """Number of even Smith factors: the largest k with (Z/2)^k inside H1."""
    return rank(columns, P) - rank(columns, 2)


def small_cycles(limit):
    """Every independent mod 2 cycle up to relabelling (repeats allowed): keep closing the first odd edge."""
    found = []

    def grow(tris, odd, n, basis, banned):
        if not odd:
            found.append(set(tris))
            return
        a, b = min(odd)
        banned = set(banned)
        for v in range(n + 1):  # n itself is a new vertex and comes last
            t = tuple(sorted((a, b, v)))
            if v in (a, b) or t in tris or t in banned:
                continue
            rest = odd ^ set(combinations(t, 2))
            if len(rest) <= 3 * (limit - len(tris) - 1):
                row = residue(basis, boundary(t), P)
                if row:
                    grow(tris + [t], rest, max(n, v + 1), basis + [row], banned)
            banned.add(t)

    t = (0, 1, 2)
    grow([t], set(combinations(t, 2)), 3, [residue([], boundary(t), P)], set())
    return found


def same(S, T):
    """Does a relabelling of the vertices take S to T?"""
    n = 1 + max(map(max, S))
    use = [sorted(Counter(v for t in X for v in t).values()) for X in (S, T)]

    def place(image):
        k = len(image)
        return k == n or any(
            all((tuple(sorted((image[x], image[y], v))) in T) == ((x, y, k) in S) for x, y in combinations(range(k), 2))
            and place(image + [v]) for v in range(n) if v not in image)
    return use[0] == use[1] and place([])


def gluings(A, B, limit):
    """Unions of at most `limit` triangles over all partial matchings of vertices (some triangle must be shared)."""
    na, nb = (1 + max(map(max, X)) for X in (A, B))
    need = len(A) + len(B) - limit
    for k in range(3, min(na, nb) + 1):
        for kept in combinations(range(nb), k):
            inside = [t for t in B if set(t) <= set(kept)]
            fresh = [v for v in range(nb) if v not in kept]
            for image in permutations(range(na), k) if len(inside) >= need else ():
                where = dict(zip(kept, image))
                shared = sum(tuple(sorted([where[x], where[y], where[z]])) in A for x, y, z in inside)
                if need <= shared < len(A):
                    where.update(zip(fresh, range(na, na + nb)))
                    yield A | {tuple(sorted(where[x] for x in t)) for t in B}


def counts(T):
    return len({v for t in T for v in t}), len({e for t in T for e in combinations(t, 2)}), len(T)


cycles = []
for S in sorted(small_cycles(14), key=len):
    if not any(same(S, R) for R in cycles):
        cycles.append(S)
print("independent cycles up to 14 triangles, as (vertices, edges, triangles):", dict(Counter(map(counts, cycles))))

tried, hits = Counter(), []
for i, A in enumerate(cycles):
    for B in cycles[i:]:
        if len(A) + 2 * len(B) <= 38:
            for T in gluings(A, B, 19):
                tried[len(T)] += 1
                if twos([boundary(t) for t in T]) >= 2:
                    hits.append(T)
print("unions tested by size:", dict(sorted(tried.items())))
print("with (Z/2)^2 in H1 at 18 or fewer triangles:", sum(len(T) < 19 for T in hits))
print("at 19 triangles:", len(hits), "labelled copies of", counts(hits[0]), "all isomorphic:", all(same(T, hits[0]) for T in hits))

# The natural route to 18: two six-vertex planes sharing two adjacent triangles.
plane = sorted(cycles[0])
s, t = next(p for p in combinations(plane, 2) if len(set(p[0]) & set(p[1])) == 2)
corners = tuple(sorted(set(s) ^ set(t)))
where = {v: v for v in s + t}
where.update(zip([v for v in range(6) if v not in where], (6, 7)))
second = [tuple(sorted(where[v] for v in u)) for u in plane]
union = set(plane) | set(second)
split = [boundary(u) for u in plane] + [
    {e + (1,) if e == corners else e: x for e, x in boundary(u).items()} for u in second if u not in plane]
print("two planes sharing two adjacent triangles:", counts(union), "even factors", twos([boundary(u) for u in union]),
      "| with a second edge joining corners", corners, "(not a simplicial complex):", twos(split))
