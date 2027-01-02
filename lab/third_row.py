"""Sharp small obstructions for additive support rows. See research/spaces/third_row.md."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product


# A digit per stage, followed by a cap.
PROGRAMS = {
    6: (("212010", 4), ("200112", 4), ("120210", 4), ("021012", 4), ("002211", 4)),
    8: (("06310524", 8), ("50234120", 8), ("00001112", 2)),
}


def projective_plane(n=8):
    """All nonempty faces of the projective plane on n=6 or n=8 stages."""
    return {s for k in range(1, n+1) for s in combinations(range(n), k)
            if all(sum(int(row[i]) for i in s) <= cap for row, cap in PROGRAMS[n])}


def canonical(n, bad):
    """Relabel by degree, trying every permutation within ties."""
    if not bad or len(bad) == n*(n-1)*(n-2)//6:
        return bad
    degrees = Counter(i for triple in bad for i in triple)
    groups = defaultdict(list)
    for i in range(n):
        groups[degrees[i]].append(i)
    choices = [permutations(groups[d]) for d in sorted(groups)]
    best = None
    for parts in product(*choices):
        labels = {v: i for i, v in enumerate(v for part in parts for v in part)}
        code = tuple(sorted(tuple(sorted(labels[v] for v in triple)) for triple in bad))
        if best is None or code < best:
            best = code
    return frozenset(best)


def odd_triples(n):
    """Coboundaries of binary edge assignments, up to relabeling."""
    if n < 2:
        raise ValueError("at least two labels required")
    families = {frozenset()}
    for last in range(2, n):
        extended = set()
        for bad in families:
            for bits in range(1 << (last-1)):
                new = {i for i in range(1, last) if bits >> (i-1) & 1}
                extra = frozenset((i, j, last) for i, j in combinations(range(last), 2)
                                  if ((0, i, j) in bad) ^ (i in new) ^ (j in new))
                extended.add(canonical(last+1, bad | extra))
        families = extended
    return families


def witnesses(n, bad):
    """Enumerate inclusion-minimal binary cycles detecting the square."""
    good = [t for t in combinations(range(n), 3) if t not in bad]
    edges = {e: 1 << i for i, e in enumerate(combinations(range(n), 2))}
    pivots, kernel = {}, []
    square = 0
    for idx, (i, j, k) in enumerate(good):
        if (0, i, j) in bad and (0, j, k) in bad:
            square |= 1 << idx
        boundary = edges[i, j] | edges[i, k] | edges[j, k]
        chain = 1 << idx
        while boundary:
            key = boundary.bit_length()-1
            if key not in pivots:
                pivots[key] = boundary, chain
                break
            col, value = pivots[key]
            boundary ^= col
            chain ^= value
        else:
            kernel.append(chain)
    if not any((chain & square).bit_count() % 2 for chain in kernel):
        return
    cycles = [0]
    for vector in kernel:
        cycles += [x ^ vector for x in cycles]
    minimal = []
    for x in sorted(cycles, key=int.bit_count):
        if (x & square).bit_count() % 2 and not any(y & x == y for y in minimal):
            minimal.append(x)
            yield [t for i, t in enumerate(good) if x >> i & 1]


def colorable(required, opposite, limit):
    """Can one assign each required triple a row avoiding all pair conflicts?"""
    required = sorted(required)
    sums = {tuple(sorted(a+b)) for a, b in combinations(opposite, 2)}
    neighbors = [set() for _ in required]
    for i, j in combinations(range(len(required)), 2):
        if tuple(sorted(required[i]+required[j])) in sums:
            neighbors[i].add(j)
            neighbors[j].add(i)

    colors = {}

    def banned(i):
        return {colors[j] for j in neighbors[i] if j in colors}

    def visit(left, used):
        if not left:
            return True
        i = max(left, key=lambda v: (len(banned(v)), len(neighbors[v])))
        for c in set(range(min(limit, used+1))) - banned(i):
            colors[i] = c
            if visit(left-{i}, max(used, c+1)):
                return True
            del colors[i]
        return False

    return visit(set(range(len(required))), 0)


def census(n=7):
    """Four-row obstructions for intersections and for unions."""
    patterns = odd_triples(n)
    active = 0
    sizes = Counter()
    for bad in patterns:
        cycles = list(witnesses(n, bad))
        active += bool(cycles)
        for cycle in cycles:
            sizes[len(cycle)] += 1
            if colorable(bad, cycle, 4) or colorable(cycle, bad, 4):
                raise AssertionError((bad, cycle))
    return len(patterns), active, dict(sorted(sizes.items()))


if __name__ == "__main__":
    for n in (6, 7):
        print(n, census(n))
