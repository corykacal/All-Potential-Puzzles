"""Two additive upper bounds. See research/spaces/two_rows.md for proofs.

betti() works in arbitrary row orders. blocks() is the constructive
opposite-order step and takes nonempty faces encoded as integer bit masks.
"""
from collections import Counter
from graphlib import TopologicalSorter
from itertools import product
from math import isqrt


def realize(dimensions, other_ranks=()):
    """One bouquet, then one connected graph per extra cycle rank.

    Return integer pairs and caps. An empty bouquet is a single point.
    """
    dimensions = tuple(dimensions)
    other_ranks = tuple(other_ranks)
    if any(not isinstance(d, int) or d < 1 for d in dimensions):
        raise ValueError("sphere dimensions must be positive integers")
    if any(not isinstance(r, int) or r < 0 for r in other_ranks):
        raise ValueError("graph ranks must be nonnegative integers")
    scale = 2*len(other_ranks)+2
    maximum = max(dimensions, default=0)
    base = maximum*(maximum+1)//2+1
    prefix = [d*base+d*(d+1)//2 for d in range(maximum+1)]
    limit = 2*prefix[-1]+2
    weights = [1] + [base+i for i in range(1, maximum+1)]
    weights.extend(limit-prefix[d] for d in dimensions)
    cap = scale*limit
    costs = [(scale*v, scale*v) for v in weights]
    for i, r in enumerate(other_ranks, 1):
        tag = 2*i
        if not r:
            costs.append((tag, cap-tag))
            continue
        p = isqrt(r)
        q, s = divmod(r, p)
        costs.extend((tag, cap-tag-int(s > 0 and j <= s)) for j in range(p+1))
        costs.extend([(cap-tag, tag)]*(q+1))
        if s:
            costs.append((cap-tag, tag+1))
    return costs, (cap, cap)


def _counts(costs, caps):
    """Ordinary two-resource 0/1 knapsack with subset size recorded."""
    a, b = caps
    table = Counter({(0, 0, 0): 1})
    for x, y in costs:
        extra = {(k+1, u+x, v+y): count for (k, u, v), count in table.items()
                 if u+x <= a and v+y <= b}
        table.update(extra)
    result = [0]*(len(costs)+1)
    for (k, _, _), count in table.items():
        result[k] += count
    return tuple(result)


def profile(costs, caps):
    """Return ordinary and shiftable face counts, indexed by cardinality."""
    costs = sorted(costs)
    if len(caps) != 2 or any(len(pair) != 2 for pair in costs):
        raise ValueError("exactly two resources required")
    if any(x < 0 or y < 0 for x, y in [caps, *costs]):
        raise ValueError("costs and caps must be nonnegative")
    shifted = list(costs)
    last = None
    for i, (x, y) in enumerate(costs):
        if last is None or y < costs[last][1]:
            if last is not None:
                shifted[last] = x, costs[last][1]
            last = i
    if last is not None:
        shifted[last] = caps[0]+1, costs[last][1]
    return _counts(costs, caps), _counts(shifted, caps)


def betti(costs, caps):
    """Ordinary Betti numbers in degrees 0 through n-1, including zeros."""
    faces, good = profile(costs, caps)
    n = len(faces) - 1
    faces += (0,)
    good += (0,)
    return tuple((faces[1] if k == 1 else good[k]) + good[k+1] - faces[k+1]
                 for k in range(1, n+1))


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def sphere(face):
    """Facets of the join of boundaries on extended consecutive runs."""
    runs = []
    while face:
        start = face & -face
        end = start
        while face & end:
            end <<= 1
        face ^= end - start
        extended = 2*end - start
        runs.append([extended ^ bit for bit in _bits(extended)])
    return {sum(parts) for parts in product(*runs)}


def blocks(faces):
    """Ordered (lower, upper) pairs. Upper 0 means one critical cell.

    Requires the intersection of left- and right-shifted complexes,
    with consecutive vertex labels starting at bit 0 and no ghost vertices.
    """
    faces = set(faces) - {0}
    matched = {}
    for top in faces:
        if top.bit_count() == 1 or top << 1 in faces:
            continue
        partial = top
        for pivot in reversed(list(_bits(top))):
            partial += pivot  # replace the pivot bit by the next higher bit
            if partial not in faces:
                low = top ^ pivot
                if low in matched or low << 1 not in faces:
                    raise ValueError("invalid opposite-order matching")
                matched[low] = top
                break
    owner = {top: low for low, top in matched.items()}
    dependencies = {}
    for low in faces - owner.keys():
        top = matched.get(low)
        if top:
            peers = {top ^ bit for bit in _bits(top)}
        elif low.bit_count() > 1:
            peers = sphere(low)
        else:
            peers = set()
        needs = {low ^ bit for bit in _bits(low)} | peers
        dependencies[low] = {owner.get(t, t) for t in needs - {low, 0}}
    return [(low, matched.get(low, 0))
            for low in TopologicalSorter(dependencies).static_order()]
