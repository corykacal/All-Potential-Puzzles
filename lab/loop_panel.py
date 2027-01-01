"""Compile partial marked-loop requests into an optimal binary travel panel."""
from itertools import combinations
from math import comb

if __package__:
    from .loop_space import realize
else:
    from loop_space import realize


def short_possible(equations, target):
    """All words positive, length at most two, one target letter of order two."""
    forced = set()
    links = {}
    for w in equations:
        if len(w) == 1:
            forced.add(w[0])
        elif len(w) == 2:
            a, b = w
            links.setdefault(a, set()).add(b)
            links.setdefault(b, set()).add(a)
        elif w:
            raise ValueError("Only unary and binary identities are supported")
    pending = list(forced)
    for v in pending:
        for x in links.get(v, ()):
            if x not in forced:
                forced.add(x)
                pending.append(x)
    return target not in forced


def positive_triples(n, identities):
    """Positive equations with fresh names for inverses and long prefixes."""
    # Original generators 1..n retain their names. Empty words are vacuous.
    if type(n) is not int or n < 1:
        raise ValueError("Need a positive alphabet size")
    out = [(i, i+n) for i in range(1, n+1)]
    last = 2*n
    for word in identities:
        word = tuple(word)
        if any(type(i) is not int or not 1 <= abs(i) <= n for i in word):
            raise ValueError("Bad signed letter")
        w = [i if i > 0 else n-i for i in word]
        if not w:
            continue
        x = w[0]
        for y in w[1:-2]:
            # The new symbol last+1 equals x*y, with inverse last+2.
            out.extend([(last+1, last+2), (x, y, last+2)])
            x = last+1
            last += 2
        out.append((x, *w[max(1, len(w)-2):]))
    return last, out


def validate(n, edges):
    if type(n) is not int or n < 1:
        raise ValueError("Need at least one request")
    result = set()
    for edge in edges:
        edge = tuple(edge)
        if any(type(x) is not int or not 0 <= x < n for x in edge):
            raise ValueError("Unknown vertex")
        if len(set(edge)) != len(edge) or len(edge) < 2:
            raise ValueError("A test needs at least two distinct letters")
        result.add(tuple(sorted(edge)))
    return sorted(result)


def coloring(n, edges):
    """Smallest number of colors with no monochromatic hyperedge."""
    incident = [[] for _ in range(n)]
    for edge in validate(n, edges):
        for x in edge:
            incident[x].append(edge)
    order = sorted(range(n), key=lambda i: -len(incident[i]))
    colors = [-1]*n

    def visit(i, used, bound):
        if i == n:
            return tuple(colors)
        x = order[i]
        for c in range(min(used+1, bound)):
            colors[x] = c
            if not any(all(colors[j] == c for j in e) for e in incident[x]):
                found = visit(i+1, max(used, c+1), bound)
                if found is not None:
                    return found
        colors[x] = -1
        return None

    for k in range(1, n+1):
        answer = visit(0, 0, k)
        if answer is not None:
            return answer
    raise AssertionError("Singleton colors always suffice")


def ranks(n, edges):
    """One distinct middle-layer switch setting per color."""
    colors = coloring(n, edges)
    d = 0
    while comb(d, d//2) <= max(colors):
        d += 1
    levels = [tuple(int(i in s) for i in range(d))
              for s in combinations(range(d), d//2)]
    return tuple(levels[c] for c in colors)


def panel(n, edges):
    """Return request settings and a single fixed housing with marked loops."""
    edges = validate(n, edges)
    settings = ranks(n, edges)
    zero = (0,)*len(settings[0])
    tests = [tuple(x+1 for x in e) for e in edges]
    relators = [(zero, w+w) for w in tests]
    relators.extend((q, (i+1,)) for i, q in enumerate(settings))
    return settings, realize([zero]*n, relators, settings, strategy='compact')
