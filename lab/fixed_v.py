"""A fixed group housing for all finite group diagrams. See research/words/fixed_v.md."""
from functools import lru_cache
from itertools import product

if __package__:
    from .universal_panel import projection_panel
else:
    from universal_panel import projection_panel


def presentation():
    """Bleak and Quick (2.4), https://doi.org/10.4171/GGD/433. Uppercase means inverse."""
    equations = (
        'aa', 'bbb', 'ab'*4, 'C'+'ac'*2+'a',
        'caBaba'*2+'cb'+'cabaBa'*2,
        'a'+'cb'*2+'a'+'Bc'*2+'bcabcBcaBacB'+'cb'*2+'aB',
        'aBcbc'+'aB'*2+'cbcBa'+'Bc'*2+'babcBcaB',
        'ca'+'Bc'*2+'bacabacbc'+'Bca'*2+'b'+'cB'*2+'acb'*2+'cBcaB',
    )
    signs = dict(zip("abcABC", (1, 2, 3, -1, -2, -3)))
    return tuple(tuple(signs[x] for x in w) for w in equations)


def apparatus(settings=((),), *, linear=False):
    """The geometry depends on the panel alone, never on the target groups."""
    return projection_panel(3, presentation(), settings, linear=linear)


def inverse(word):
    return tuple(-x for x in reversed(word))


# Right actions. An address stands for all infinite binary sequences starting there.
A = {'00': '01', '01': '00', '1': '1'}
B = {'00': '00', '01': '10', '10': '11', '11': '01'}
C = {'00': '1', '01': '01', '1': '00'}
RULES = {1: A, -1: A, 2: B, -2: {b: a for a, b in B.items()}, 3: C, -3: C}
TOP = ('00', '01', '10', '11')


def reduce_table(pairs):
    """Merge sibling pairs with identical suffix action."""
    stack = []
    for x, y in sorted(pairs):
        stack.append((x, y))
        while len(stack) >= 2:
            a, b = stack[-2]
            c, d = stack[-1]
            if (not a.endswith('0') or not b.endswith('0') or
                    c != a[:-1]+'1' or d != b[:-1]+'1'):
                break
            stack[-2:] = [(a[:-1], b[:-1])]
    return tuple(stack)


def table(word):
    """Exact equality by common prefix refinement, without a depth cutoff."""
    pairs = (('', ''),)
    for x in word:
        if type(x) is not int or x not in RULES:
            raise ValueError("Unknown V letter")
        result = []
        for a, b in pairs:
            for u, v in RULES[x].items():
                if b.startswith(u):
                    result.append((a, v+b[len(u):]))
                elif u.startswith(b):
                    result.append((a+u[len(b):], v))
        pairs = reduce_table(result)
    return pairs


def action(prefix, word):
    """Apply a word to a cylinder whenever no splitting is required."""
    for x in word:
        for u, v in RULES[x].items():
            if prefix.startswith(u):
                prefix = v+prefix[len(u):]
                break
        else:
            raise ValueError("Input address needs refinement")
    return prefix


@lru_cache(None)
def top_words():
    """All permutations of the first two bits by shortest words in a and b."""
    found = {TOP: ()}
    pending = [TOP]
    for basis in pending:
        for x in (1, 2, -2):
            moved = tuple(action(u, (x,)) for u in basis)
            if moved not in found:
                pending.append(moved)
                found[moved] = found[basis]+(x,)
    return found


def swap(s, t):
    """Interchange two disjoint prefixes of length >= 2, fixing the complement."""
    if (min(len(s), len(t)) < 2 or set(s+t)-{'0', '1'} or
            s.startswith(t) or t.startswith(s)):
        raise ValueError("Need incomparable binary addresses of length at least two")
    path = ()
    while max(len(s), len(t)) > 2:
        if len(s) < len(t):
            s, t = t, s
        i, j = TOP.index(s[:2]), TOP.index(t[:2])
        w = next(w for p, w in top_words().items()
                 if p[i] == '00' and (i == j or p[j] == '01'))+(3,)
        path += w
        s, t = action(s, w), action(t, w)
    pair = tuple(t if u == s else s if u == t else u for u in TOP)
    return path+top_words()[pair]+inverse(path)


def permutation(images):
    """Compile a permutation of 0..n-1. Unused binary leaves remain fixed."""
    p = tuple(images)
    if any(type(i) is not int for i in p) or sorted(p) != list(range(len(p))):
        raise ValueError("Expected a permutation")
    depth = max(2, (len(p)-1).bit_length())
    labels = [format(i, f'0{depth}b') for i in range(len(p))]
    return _permute(p, labels)


def _permute(p, labels):
    visited = set()
    word = []
    for i in range(len(p)):
        if i in visited:
            continue
        visited.add(i)
        j = p[i]
        while j != i:
            visited.add(j)
            a, b = labels[i], labels[j]
            for tag in (('0', '1') if min(len(a), len(b)) < 2 else ('',)):
                word.extend(swap(a+tag, b+tag))
            j = p[j]
    return tuple(word)


def full_code(n):
    """Balanced complete binary prefix code with exactly n leaves."""
    if type(n) is not int or n < 1:
        raise ValueError("Require a positive number of leaves")
    k = n.bit_length()-1
    if not k:
        return ('',)
    labels = [format(i, f'0{k}b') for i in range(1 << k)]
    return tuple(a+s for i, a in enumerate(labels)
                 for s in (('0', '1') if i < n-len(labels) else ('',)))


def check_code(code, n):
    if len(code) != n or not code or any(set(u)-{'0', '1'} for u in code):
        raise ValueError("Need one binary address per element")
    ordered = sorted(code)
    if any(b.startswith(a) for a, b in zip(ordered, ordered[1:])):
        raise ValueError("Overlapping cylinders")
    k = max(map(len, code))
    if sum(1 << (k-len(u)) for u in code) != 1 << k:
        raise ValueError("Use the whole binary space")


def upgrade(mul, larger, inclusion, code=None):
    """Refine a right-regular action using left cosets, retaining the old action."""
    n = len(mul)
    code = full_code(n) if code is None else tuple(code)
    check_code(code, n)
    valid_group(mul)
    valid_group(larger)
    f = tuple(inclusion)
    if (len(f) != n or len(set(f)) != n or
            any(type(x) is not int or not 0 <= x < len(larger) for x in f) or
            any(larger[f[x]][f[y]] != f[mul[x][y]] for x, y in product(range(n), repeat=2))):
        raise ValueError("Require an injective homomorphism")
    tags = iter(full_code(len(larger)//n))
    new = [None]*len(larger)
    for r in range(len(larger)):
        if new[r] is None:
            tag = next(tags)
            for i, g in enumerate(f):
                new[larger[r][g]] = code[i]+tag
    return tuple(new)


def valid_group(mul):
    """Right-regular representation in V. Check the supplied multiplication table."""
    rows = tuple(tuple(row) for row in mul)
    n = len(rows)
    if not n or any(len(row) != n for row in rows):
        raise ValueError("Expected a nonempty square multiplication table")
    if any(type(i) is not int or not 0 <= i < n for row in rows for i in row):
        raise ValueError("Group elements must be numbered from zero")
    if any(sorted(row) != list(range(n)) for row in rows):
        raise ValueError("Right translations must be distinct")
    if any(rows[rows[i][j]][k] != rows[i][rows[j][k]] for i, j, k in product(range(n), repeat=3)):
        raise ValueError("Table is not associative")
    if any(len(set(p)) != n for p in zip(*rows)):
        raise ValueError("Right translations must be permutations")
    return rows


def regular_words(mul, code=None):
    rows = valid_group(mul)
    code = full_code(len(rows)) if code is None else tuple(code)
    check_code(code, len(rows))
    return tuple(_permute(p, code) for p in zip(*rows))


def embed(panel, groups, arrows, codes=None):
    """Compile finite group diagrams. Supply every strict comparison in arrows.

    groups[q] is a multiplication table. arrows[p, q][x] is the image of
    element x. Return the signed words for every element of every group.
    """
    if set(groups) != set(panel.settings):
        raise ValueError("Declare one group at each setting")
    g = {q: tuple(map(tuple, rows)) for q, rows in groups.items()}
    regular = {q: regular_words(mul, None if codes is None else codes[q])
               for q, mul in g.items()}
    up = {p: [q for q in g if all(x <= y for x, y in zip(p, q))] for p in g}
    if set(arrows) != {(p, q) for p in g for q in up[p] if p != q}:
        raise ValueError("Supply exactly the strict comparisons")
    maps = {edge: tuple(f) for edge, f in arrows.items()}
    for p in g:
        maps[p, p] = tuple(range(len(g[p])))
    for (p, q), f in maps.items():
        if len(f) != len(g[p]) or any(type(y) is not int or not 0 <= y < len(g[q]) for y in f):
            raise ValueError("Image outside target group or wrong map size")
        if any(f[g[p][x][y]] != g[q][f[x]][f[y]] for x in maps[p, p] for y in maps[p, p]):
            raise ValueError("Not a homomorphism")
    for p in g:
        for q in up[p]:
            for r in up[q]:
                if any(maps[q, r][maps[p, q][x]] != maps[p, r][x] for x in maps[p, p]):
                    raise ValueError("Diagram does not commute")
    return {p: tuple(panel.encode({q: regular[q][maps[p, q][x]] for q in up[p]})
                     for x in maps[p, p]) for p in g}


def project(panel, q, word):
    """Decode a product word exactly at any panel setting."""
    if q not in panel.kits or panel.size != 3:
        raise ValueError("Need a V product at a specified setting")
    factors = [[] for _ in panel.settings]
    for x in word:
        if type(x) is not int or not 1 <= abs(x) <= 3*len(factors):
            raise ValueError("Unknown letter")
        i, a = divmod(abs(x)-1, 3)
        factors[i].append((a+1) if x > 0 else -(a+1))
    return {r: table(w) for r, w in zip(panel.settings, factors)
            if all(a <= b for a, b in zip(q, r))}


def contracts(panel, q, word):
    return all(t == (('', ''),) for t in project(panel, q, word).values())
