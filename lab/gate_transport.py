"""Equal masked timing, equal homology, different cohomology products.

python -B lab/gate_transport.py 3
All output stays in memory. The three pieces share vertex zero.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations

if __package__:
    from .dock_rank import links, orders, span
else:
    from dock_rank import links, orders, span


def bits(f):
    while f:
        yield (f & -f).bit_length() - 1
        f &= f - 1


def generate(k, compact=False):
    m, (even, odd) = links(str(k))
    d = m // 2
    # The shared cap removes the second pair's first label and adds
    # the first pair's second label. It contains the entire first pair.
    cap = ({2*i for i in range(d)} - {2}) | {1}
    common = {v: 3*v for v in cap} if compact else {0: 0}
    unused = iter(range(3*m, 5*m + 2))
    def embedding():
        return [common[i] if i in common else next(unused) for i in range(m)]
    plain, suspension = embedding(), embedding()
    north = 3*max(cap) + 1 if compact else next(unused)
    south = next(unused)

    def build(product, other):
        result = {0}
        for f in product:
            if not f:
                continue
            vs = tuple(bits(f))
            for a, b in combinations(range(3), 2):
                # Each chain over an edge is a face of a path switching
                # from a to b at one of the projected vertices.
                for pivot in range(len(vs)):
                    mask = (sum(1 << (3*i + a) for i in vs[:pivot+1])
                            | sum(1 << (3*i + b) for i in vs[pivot:]))
                    part = mask
                    while part:
                        result.add(part)
                        part = (part - 1) & mask
        for f in other:
            def embed(ids):
                return sum(1 << ids[v] for v in bits(f))
            result.add(embed(plain))
            base = embed(suspension)
            result.update((base, base | (1 << north), base | (1 << south)))
        return result

    return south + 1, (build(even, odd), build(odd, even))


def marginals(faces, k):
    """Count faces of each size containing each mask of size at most k."""
    hist = Counter()
    for f in faces:
        part = f
        while True:
            if part.bit_count() <= k:
                hist[f.bit_count(), part] += 1
            if not part:
                break
            part = (part - 1) & f
    return hist


def invariants(faces):
    """Compute Betti numbers and the top quotient by ALL positive cup products."""
    layers = [sorted(f for f in faces if f.bit_count() == d)
              for d in range(1, max(map(int.bit_count, faces)) + 1)]
    idx = [{f: i for i, f in enumerate(L)} for L in layers]
    top = len(layers) - 1
    cob = []
    reps = []
    for d, layer in enumerate(layers):
        # Incidence rows for delta^d. Transpose for its image generators.
        rows = []
        cols = [0] * len(layer)
        if d < top:
            for j, face in enumerate(layers[d+1]):
                support = [idx[d][face ^ (1 << v)] for v in bits(face)]
                rows.append(sum(1 << i for i in support))
                for i in support:
                    cols[i] |= 1 << j
        equations = span(rows)
        basis = span(cob)
        representatives = []
        for i in range(len(layer)):
            if i in equations:
                continue
            x = 1 << i
            for p in sorted(equations):
                if (x & equations[p]).bit_count() % 2:
                    x |= 1 << p
            while x:
                p = x.bit_length() - 1
                if p not in basis:
                    basis[p] = x
                    representatives.append(x)
                    break
                x ^= basis[p]
        reps.append(representatives)
        if d < top:
            cob = cols

    def products():
        # Use the ordered simplicial cup formula, sharing the split vertex.
        for d in range(1, top):
            if not reps[d] or not reps[top - d]:
                continue
            pairs = []
            for f in layers[top]:
                cut = 1 << tuple(bits(f))[d]
                pairs.append((idx[d][f & (2*cut - 1)], idx[top-d][f & -cut]))
            for x in reps[d]:
                for y in reps[top - d]:
                    yield sum(1 << i for i, (a, b) in enumerate(pairs)
                              if x >> a & y >> b & 1)

    return tuple(map(len, reps)), len(layers[top]) - len(span([*cob, *products()]))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, choices=(2, 3, 4))
    parser.add_argument('--compact', action='store_true', help='share a simplex across pieces')
    args = parser.parse_args()
    s, pair = generate(args.k, args.compact)
    print('numbered switches', s)
    for item in pair:
        print('nonempty faces', len(item)-1, 'orders', orders(s, item),
              'Betti and top quotient', invariants(item))
    print('matched', marginals(pair[0], args.k) == marginals(pair[1], args.k))
