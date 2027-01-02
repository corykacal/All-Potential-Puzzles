"""Patches of a support with seven-torsion and seven extra triangle incidences.

See research/spaces/seven_excess.md. Plain Python. Vertices 0 and 1 are the hubs,
2, 3, 4 the middle vertices, 5 and up lie off the branch graph.
"""
from collections import Counter
from itertools import combinations, permutations, product

ROWS = P, Q, R, S = (2, -1, 0), (0, 2, -1), (-1, 0, 2), (-1, -1, -1)


def minus(row):
    return tuple(-x for x in row)


def theta(direct, others):
    """Rows on the edges (a, b), a < b, of four paths from hub 0 to hub 1."""
    flow = {(0, 1): direct}
    for m, row in zip((2, 3, 4), others):
        flow[0, m], flow[1, m] = row, minus(row)
    return flow


# Up to isomorphism, a common sign and rotating the three colors.
CASES = {"S": theta(S, (P, Q, R)), "P": theta(P, (Q, R, S))}


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(3):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(r+1, len(rows)):
            a, b = rows[r][c], rows[i][c]
            rows[i] = [a*y-b*x for x, y in zip(rows[r], rows[i])]
        r += 1
    return r


def candidate_rows(degree):
    """Signed color counts possible on an edge in this many triangles."""
    span = range(-degree, degree+1)
    return [r for r in product(span, repeat=3)
            if sum(map(abs, r)) <= degree and (sum(r)-degree) % 2 == 0
            and (r[0]+2*r[1]+4*r[2]) % 7 == 0]


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(1, total-parts+2):
        for rest in compositions(total-first, parts-1):
            yield (first,)+rest


def flows(cost=7):
    """Every labelled flow on 0..4 of this cost with independent color sums.

    Cancellation, zero rows and disconnected graphs are allowed. At cost at most
    seven a cycle rank of three leaves no room for a sixth vertex.
    """
    table = {d: candidate_rows(d) for d in range(3, cost+3)}
    pairs = list(combinations(range(5), 2))
    for m in range(3, cost+1):
        for graph in combinations(pairs, m):
            last = {v: i for i, e in enumerate(graph) for v in e}
            for costs in compositions(cost, m):
                # Each triangle corner uses two edges, so degrees at a vertex sum to even.
                if any(sum(c for c, e in zip(costs, graph) if v in e) % 2 for v in last):
                    continue
                stack = [((), {v: (0, 0, 0) for v in last})]
                while stack:
                    done, flux = stack.pop()
                    i = len(done)
                    if i == m:
                        if rank(done) == 3:
                            yield dict(zip(graph, done)), costs
                        continue
                    a, b = graph[i]
                    for row in table[costs[i]+2]:
                        x = tuple(s-t for s, t in zip(flux[a], row))
                        y = tuple(s+t for s, t in zip(flux[b], row))
                        if not (last[a] == i and any(x) or last[b] == i and any(y)):
                            stack.append((done+(row,), {**flux, a: x, b: y}))


def patches(flow, color, most, labels, base=5):
    """All connected patches of one color with at most this many triangles.

    A branch edge is met exactly as often, and in the directions, its row says.
    Any other edge is met twice, in opposite directions, or not at all. Triangles
    are added only across open edges of the second kind, so a patch is connected.
    Labels from base on are introduced in increasing order.
    """
    due = {}
    for (a, b), row in flow.items():
        due[a, b], due[b, a] = max(0, row[color]), max(0, -row[color])
    open_, used, faces, found = set(), set(), [], []

    def undo(log):
        for kind, p, q in reversed(log):
            if kind == 0:
                due[p, q] += 1
            elif kind == 1:
                open_.add((p, q))
            else:
                used.remove((min(p, q), max(p, q)))
                open_.remove((q, p))

    def add(p, q, w):
        """Spend the other two sides of the triangle p, q, w, or return None."""
        log = []
        for a, b in ((q, w), (w, p)):
            if (a, b) in due:
                if not due[a, b]:
                    undo(log)
                    return None
                due[a, b] -= 1
                log.append((0, a, b))
            elif (a, b) in open_:
                open_.remove((a, b))
                log.append((1, a, b))
            elif (min(a, b), max(a, b)) in used:
                undo(log)
                return None
            else:
                used.add((min(a, b), max(a, b)))
                open_.add((b, a))
                log.append((2, a, b))
        return log

    def grow(p, q, top):
        for w in range(min(top+1, labels)):
            if w in (p, q):
                continue
            log = add(p, q, w)
            if log is not None:
                faces.append((p, q, w))
                search(max(top, w+1))
                faces.pop()
                undo(log)

    def search(top):
        rest = sum(due.values())
        if not open_:
            if not rest:
                found.append((tuple(faces), frozenset(used)))
            return
        if rest+len(open_) > 3*(most-len(faces)):
            return
        best = None
        for p, q in sorted(open_):
            count = 0
            for w in range(min(top+1, labels)):
                if w not in (p, q):
                    log = add(p, q, w)
                    if log is not None:
                        undo(log)
                        count += 1
            if best is None or count < best[0]:
                best = count, p, q
        _, p, q = best
        open_.remove((p, q))
        grow(p, q, top)
        open_.add((p, q))

    p, q = max(due, key=lambda e: (due[e] > 0, -due[e], e))
    due[p, q] -= 1
    grow(p, q, base)
    return found


def least(flow, color, labels=9, limit=12):
    """Fewest triangles in a patch of this color, with all patches that size."""
    for most in range(1, limit+1):
        found = patches(flow, color, most, labels)
        if found:
            return most, found
    return None


def relabelled(found, labels, base=5):
    """Every renaming of the labels off the branch graph, keyed by used edges."""
    out = {}
    for faces, used in found:
        for tail in permutations(range(base, labels)):
            name = tuple(range(base))+tail
            edges = frozenset(tuple(sorted((name[a], name[b]))) for a, b in used)
            image = tuple(tuple(name[a] for a in t) for t in faces)
            out[edges, frozenset(map(frozenset, image))] = image
    return [(edges, image) for (edges, _), image in out.items()]


def supports(flow, triangles, labels):
    """Triples of patches sharing no ordinary edge, with this many triangles."""
    low = [least(flow, c, labels)[0] for c in range(3)]
    spare = triangles-sum(low)
    if spare < 0:
        return
    lists = [patches(flow, c, low[c]+spare, labels) for c in range(3)]
    first = [(used, faces) for faces, used in lists[0]]
    second, third = (relabelled(x, labels) for x in lists[1:])
    for a, f in first:
        for b, g in second:
            if len(f)+len(g)+low[2] > triangles or a & b:
                continue
            both = a | b
            for c, h in third:
                if len(f)+len(g)+len(h) == triangles and not both & c:
                    yield f, g, h


# Three patches of nine triangles each on eleven vertices and 37 edges.
WITNESS = (
    ("105", "152", "506", "602", "254", "456", "240", "461", "162"),
    ("108", "187", "173", "803", "832", "827", "231", "370", "072"),
    ("1,0,10", "1,10,9", "194", "10,0,4", "10,4,3", "10,3,9", "341", "490", "093"),
)


def witness():
    def read(text):
        return tuple(map(int, text.split(",") if "," in text else text))
    return tuple(tuple(map(read, patch)) for patch in WITNESS)


def counts(faces):
    edges = Counter(tuple(sorted(e)) for t in faces for e in combinations(t, 2))
    return len({v for t in faces for v in t}), len(edges), len(faces)


if __name__ == "__main__":
    seen = list(flows())
    print("flows of cost seven on five labels:", len(seen),
          "degree sequences", sorted({tuple(sorted(Counter(v for e in f for v in e).values()))
                                      for f, _ in seen}))
    for name, flow in CASES.items():
        low = [least(flow, c) for c in range(3)]
        print("direct path", name, "least patches", [n for n, _ in low],
              "choices", [len(x) for _, x in low],
              "supports with 25:", sum(1 for _ in supports(flow, 25, 9)),
              "with 27 on ten:", sum(1 for _ in supports(flow, 27, 10)))
    for patch in witness():
        print(" ".join("-".join(map(str, t)) for t in patch))
