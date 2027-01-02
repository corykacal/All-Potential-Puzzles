"""Eight stages with a loop of exact order three or four. See research/spaces/third_row.md."""
from itertools import combinations


# Each string lists weights for stages 0 through 7.
ROWS = {
    3: (("31322000", 6), ("23012054", 8), ("00312154", 8),
        ("20031513", 7), ("05122304", 8)),
    4: (("13020245", 8), ("51036240", 11), ("50630421", 11),
        ("05321420", 8), ("00235124", 9)),
}


# Raise switch A to take the higher cap in the last four rows (order 3).
# Raise switch B to take the higher cap in the first four rows (order 4).
PERMUTATION = (0, 4, 5, 2, 6, 3, 1, 7)
DUAL = (
    ("31322000", 6, 8), ("23012054", 8, 12),
    ("20031513", 7, 11), ("05122304", 8, 9),
    ("10204235", 10, 8), ("56204310", 15, 11),
    ("50462301", 12, 11), ("01432250", 10, 8),
)


def settings(a, b):
    """Switches are independent. Each controls four travel caps."""
    return [(w, max(x, y) if (a if x > y else b) else min(x, y))
            for w, x, y in DUAL]


def supports(rows):
    """The nonempty faces allowed by a tuple of cap tests."""
    return {s for k in range(1, 9) for s in combinations(range(8), k)
            if all(sum(int(w[i]) for i in s) <= b for w, b in rows)}


def forbidden(faces):
    """Minimal forbidden supports for an eight-vertex two-complex."""
    return [s for k in range(2, 5) for s in combinations(range(8), k)
            if s not in faces and all(t in faces for t in combinations(s, k-1))]


def presentation(triangles, loop=(0, 2, 3, 0)):
    """Certify a one-generator presentation by eliminating single occurrences."""
    # Contract a spanning tree. Positive labels run from low to high vertex.
    if not loop or loop[0] != loop[-1]:
        raise ValueError('A marked loop must be closed')
    vertices = {v for t in triangles for v in t}
    reached = {min(vertices)}
    labels = {}
    edges = sorted({e for t in triangles for e in combinations(t, 2)})
    while vertices - reached:
        edge = next(e for e in edges if len(reached.intersection(e)) == 1)
        reached.update(edge)
        labels[edge] = 0
    remaining = set()
    for e in edges:
        if e not in labels:
            labels[e] = len(remaining) + 1
            remaining.add(labels[e])

    def inverse(w):
        return [-x for x in reversed(w)]

    def reduce_loop(word):
        stack = []
        for x in word:
            if x:
                if stack and stack[-1] == -x:
                    stack.pop()
                else:
                    stack.append(x)
        while stack and stack[0] == -stack[-1]:
            stack = stack[1:-1]
        return stack

    relations = [reduce_loop([labels[a, b], labels[b, c], -labels[a, c]])
                 for a, b, c in triangles]
    marked = [labels[a, b] if a < b else -labels[b, a]
              for a, b in zip(loop, loop[1:])]
    while len(remaining) > 1:
        w = next(w for w in sorted(relations, key=len)
                 if any(w.count(x) + w.count(-x) == 1 for x in w))
        relations.remove(w)
        j = next(j for j, x in enumerate(w) if w.count(x) + w.count(-x) == 1)
        g = w[j]
        remaining.remove(abs(g))
        replacement = inverse(w[j+1:] + w[:j])
        sub = {g: replacement, -g: inverse(replacement)}
        marked = [y for x in marked for y in sub.get(x, [x])]
        relations = [reduce_loop(y for x in t for y in sub.get(x, [x]))
                     for t in relations]
    if len(relations) != 1:
        raise ValueError('Expected a one-relator presentation')
    d = len(relations[0])
    if not d:
        raise ValueError('Expected a nontrivial final relation')
    return d, sum((x > 0) - (x < 0) for x in marked) % d
