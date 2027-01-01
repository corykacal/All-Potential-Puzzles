"""Compile a group presentation to nine stable travel readings, or eleven at linear precision."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import count

if __package__:
    from .incidence_limits import Solid, stabilize
else:
    from incidence_limits import Solid, stabilize


@dataclass
class Kit:
    generators: tuple       # edge 0 is the tree, then the marked generator edges
    ends: dict              # edge -> ordered endpoints
    boundaries: dict        # face -> boundary edges in cyclic order
    model: object
    caps: tuple
    radius: tuple

    def loop(self, word):
        """A marked walk in stage IDs, based at the first vertex."""
        base, other = self.ends[self.generators[0]]
        result = [base]
        for x in word:
            if type(x) is not int or not 1 <= abs(x) < len(self.generators):
                raise ValueError('Expected nonzero signed generator numbers')
            a, b = self.generators[abs(x)], self.generators[0]
            if x < 0:
                a, b = b, a
            result.extend((a, other, b, base))
        return result

    def sample(self, pair, t):
        """A canonical timed motion on one leg of a marked loop."""
        a, b = pair
        if not 0 <= t <= 1 or a not in self.ends.get(b, ()) and b not in self.ends.get(a, ()):
            raise ValueError('Expected an incident vertex and edge, and a parameter in [0,1]')
        u = [0]*self.model.n
        u[a], u[b] = 1-F(t), F(t)
        return self.model.canonical(u)


def _vertex_row(score, members, shared):
    # A vertex reserves capacity for one edge and one face, or one rank alone.
    m = max(score.values())
    residual = [2**(m-j+1)-2 if shared else m-j for j in range(m+1)]
    den = 2*residual[0]+1
    row = {v: F(den-residual[t], den) for v, t in score.items()}
    for cell, vertices in members.items():
        w = residual[max(score[v] for v in vertices)] // (2 if shared else 1)
        if w:
            row[cell] = F(w, den)
    return row


def compile_group(n, relators, *, linear=False):
    """All generators and relations present from the start."""
    gen, ends, faces, support, _ = presentation_cells(n, relators, linear=linear)
    model, caps, radii = stabilize(support, {(): support.limits([1]*len(support.groups))})
    return Kit(gen, ends, faces, model, caps[()], radii)


def presentation_cells(n, relators, *, linear=False):
    """Use regular cells with parallel edges and a private polygon in each disk."""
    if type(n) is not int or n < 0:
        raise ValueError('Expected a nonnegative generator count')
    ids = count()
    u, v, c = next(ids), next(ids), next(ids)
    gen = tuple(next(ids) for _ in range(n+1))
    ends = {e: (u, v) for e in (c, *gen)}
    h = next(ids)
    faces = {h: (c, gen[0])}
    rings, disks = [], []
    private = []
    groups = {e: [] for e in ends}
    for word in relators:
        walk = [c, c]  # a free out-and-back, used to cut the cyclic order
        for x in word:
            if type(x) is not int or not 1 <= abs(x) <= n:
                raise ValueError('Expected nonzero signed generator numbers')
            step = (gen[abs(x)], gen[0])
            walk.extend(step if x > 0 else step[::-1])
        if len(walk) == 2:
            continue
        ring = [next(ids) for _ in walk]
        spokes = [next(ids) for _ in walk]
        rim = [next(ids) for _ in walk]
        quad = [next(ids) for _ in walk]
        center = next(ids)
        for i, e in enumerate(walk):
            j = (i+1) % len(walk)
            ends[spokes[i]] = (v if i % 2 else u, ring[i])
            ends[rim[i]] = (ring[i], ring[j])
            faces[quad[i]] = (e, spokes[j], rim[i], spokes[i])
            groups[e].append(quad[i])
        faces[center] = tuple(rim)
        rings.append(ring)
        disks.append((center, quad))
        private.append(range(ring[0], center+1))
    corners = {f: {x for e in cycle for x in ends[e]} for f, cycle in faces.items()}
    members = {**ends, **corners}

    # Two local tests use quarters, irrespective of the number of disks.
    special = {ring[-1] for ring in rings}
    first = {u: 1, v: F(3, 4)}
    second = {x: 1 for x in special}
    second[v] = F(1, 2)
    for cell, points in members.items():
        if u not in points:
            first[cell] = F(1 if v in points else 2, 4)
        if special.isdisjoint(points):
            second[cell] = F(3 if u in points and v not in points else 1, 4)
    rows = [first, second]
    for rev in (False, True):
        score = {u: 0, v: 0}
        start = 0
        for ring in (rings[::-1] if rev else rings):
            path = ring[:-1]
            score[ring[-1]] = start
            score.update({x: j for j, x in enumerate(path[::-1] if rev else path, start)})
            start += len(path)
        if linear:
            rows.extend(_vertex_row(score, cells, False) for cells in (ends, corners))
        else:
            rows.append(_vertex_row(score, members, True))

    # H belongs to both adjacent blocks c and e_0 in the two base orders.
    base = groups[c]+[h]+[q for e in gen for q in groups[e]]
    centers = [d for d, _ in disks]
    orders = [base+centers, base[::-1]+centers]
    for rev in (False, True):
        order = []
        for d, quad in (disks[::-1] if rev else disks):
            path = quad[1:]+quad[:1]
            order.append(d)
            order.extend(path[::-1] if rev else path)
        orders.append(order+[h])
    for index, order in enumerate(orders):
        scores = {x: j for j, x in enumerate(order, 1)}
        ceiling = dict.fromkeys(ends, 0)
        for f, cycle in faces.items():
            for e in cycle:
                ceiling[e] = max(ceiling[e], scores[f])
        m = len(faces)
        den, offset = 2*m+1, m+1 if index == 0 else 0
        row = {f: F(offset+t, den) for f, t in scores.items()}
        row.update({e: F(den-offset-t, den) for e, t in ceiling.items() if den > offset+t})
        rows.append(row)

    support = Solid(next(ids), tuple(rows))
    return gen, ends, faces, support, tuple(private)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('generators', type=int)
    parser.add_argument('--relation', type=int, nargs='+', action='append', default=[])
    parser.add_argument('--word', type=int, nargs='*', default=[])
    parser.add_argument('--linear', action='store_true')
    args = parser.parse_args()
    kit = compile_group(args.generators, args.relation, linear=args.linear)
    print('stages', kit.model.n, 'readings', len(kit.caps), 'strict margin', min(kit.radius))
    print('center cells', sum(1 for _ in kit.model.cells()))
    print('marked stages', *kit.loop(args.word))
