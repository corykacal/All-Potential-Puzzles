"""Kinds of rule lists for two-position pieces, under faithful building.

A relation on n switches is stored as (n, mask): bit p of mask is set when the
setting p is legal, and switch i of setting p is (p >> i) & 1.

A list of relations builds a relation R faithfully when some formula, a
conjunction of copies of listed relations, each copy on pairwise different
switches, possibly with some places glued to 0 or 1, on visible switches x and
hidden switches y, has these three properties.
  1. R is exactly the set of visible settings that have a hidden completion.
  2. For every a in R the hidden completions of a form a connected set of the
     hypercube (one hidden switch moves at a time).
  3. If a and b in R differ in one switch, some hidden setting completes both.
This is structural expressibility in the sense of Gopalan, Kolaitis, Maneva
and Papadimitriou (Definition 3.1 of arXiv cs/0609072), with constants and
with every copy on different switches.

The program offers
  * tests of the three properties that no faithful building can create
    (componentwise bijunctive, OR-free, NAND-free) and of further invariants,
  * a search for faithful formulas with few hidden switches,
  * the map of the kinds of single relations on at most three switches.

python3 -B lab/rule_kinds.py top        every non-tight pair of small relations builds the clause x or y or z
python3 -B lab/rule_kinds.py chain 6    the ladder 'not all k are on' for k up to 6
python3 -B lab/rule_kinds.py map        the kinds of single relations on at most three switches
"""
import itertools
import sys
from functools import lru_cache

# ---------------------------------------------------------------- relations


def rel(n, pts):
    """Relation on n switches from a list of settings given as bit tuples or ints."""
    m = 0
    for p in pts:
        if not isinstance(p, int):
            p = sum(b << i for i, b in enumerate(p))
        m |= 1 << p
    return (n, m)


def members(r):
    n, m = r
    return [p for p in range(1 << n) if m >> p & 1]


def full(n):
    return (n, (1 << (1 << n)) - 1)


ZERO = rel(1, [0])
ONE = rel(1, [1])
OR = rel(2, [(0, 1), (1, 0), (1, 1)])
NAND = rel(2, [(0, 0), (0, 1), (1, 0)])
IMP = rel(2, [(0, 0), (0, 1), (1, 1)])          # x0 -> x1
EQ = rel(2, [(0, 0), (1, 1)])
NEQ = rel(2, [(0, 1), (1, 0)])


def clause(signs):
    """The clause that is true unless switch i equals 1 - signs[i] for all i.
    signs[i] = 1 means the literal x_i, 0 means not x_i."""
    n = len(signs)
    bad = sum((1 - s) << i for i, s in enumerate(signs))
    return (n, ((1 << (1 << n)) - 1) & ~(1 << bad))


OR3 = clause((1, 1, 1))


def not_all(k):
    """'Not all k switches are on': the ladder of the note."""
    return clause((0,) * k)


def permute(r, perm):
    """Switch i of the result is switch perm[i] of r."""
    n, m = r
    out = 0
    for p in members(r):
        q = 0
        for i in range(n):
            q |= (p >> perm[i] & 1) << i
        out |= 1 << q
    return (n, out)


def canon(r):
    n = r[0]
    return min(permute(r, pm) for pm in itertools.permutations(range(n)))


def restrict(r, fixed):
    """Fix switches: fixed maps index to 0 or 1. The rest keep their order."""
    n, m = r
    rest = [i for i in range(n) if i not in fixed]
    out = 0
    for p in members(r):
        if all((p >> i & 1) == v for i, v in fixed.items()):
            q = 0
            for j, i in enumerate(rest):
                q |= (p >> i & 1) << j
            out |= 1 << q
    return (len(rest), out)


def restrictions(r):
    """All relations obtained by fixing some switches to constants."""
    n = r[0]
    out = set()
    for k in range(n + 1):
        for idx in itertools.combinations(range(n), k):
            for vals in itertools.product((0, 1), repeat=k):
                out.add(restrict(r, dict(zip(idx, vals))))
    return out


def components(r):
    n, m = r
    left = set(members(r))
    comps = []
    while left:
        p = left.pop()
        comp, todo = {p}, [p]
        while todo:
            q = todo.pop()
            for i in range(n):
                s = q ^ (1 << i)
                if s in left:
                    left.remove(s)
                    comp.add(s)
                    todo.append(s)
        comps.append(comp)
    return comps


def apply(f, k, pts, n):
    """Apply a k-ary Boolean function coordinatewise to k settings."""
    q = 0
    for i in range(n):
        q |= f(*[(p >> i) & 1 for p in pts]) << i
    return q


# --------------------------------------------------- invariants (closed kinds)

MAJ = (lambda a, b, c: (a & b) | (a & c) | (b & c), 3)
MINORITY = (lambda a, b, c: a ^ b ^ c, 3)
AND = (lambda a, b: a & b, 2)
ORF = (lambda a, b: a | b, 2)


def threshold(k):
    """h_k: k+1 arguments, value 1 when at least k of them are 1."""
    return (lambda *xs: int(sum(xs) >= k), k + 1)


def dual_threshold(k):
    return (lambda *xs: int(sum(xs) >= 2), k + 1) if k == 1 else (lambda *xs: int(sum(xs) > 1), k + 1)


def preserves(r, op):
    """Polymorphism test: op applied to any rows of r stays in r."""
    f, k = op
    n, m = r
    pts = members(r)
    for rows in itertools.product(pts, repeat=k):
        if not m >> apply(f, k, rows, n) & 1:
            return False
    return True


def closed_on_components(r, op):
    """op applied to rows from one component of r stays in r."""
    f, k = op
    n, m = r
    for comp in components(r):
        for rows in itertools.product(sorted(comp), repeat=k):
            if not m >> apply(f, k, rows, n) & 1:
                return False
    return True


def componentwise_bijunctive(r):
    return closed_on_components(r, MAJ)


def or_free(r):
    """No OR appears after fixing all but two switches: a, a-e_i, a-e_j legal
    with a_i = a_j = 1 force a-e_i-e_j legal."""
    n, m = r
    for p in members(r):
        for i, j in itertools.combinations(range(n), 2):
            if p >> i & 1 and p >> j & 1:
                a, b = p ^ (1 << i), p ^ (1 << j)
                if m >> a & 1 and m >> b & 1 and not m >> (a ^ (1 << j)) & 1:
                    return False
    return True


def complement(r):
    n, m = r
    top = (1 << n) - 1
    return (n, sum(1 << (top ^ p) for p in members(r)))


def nand_free(r):
    return or_free(complement(r))


KINDS = {
    'componentwise bijunctive': componentwise_bijunctive,
    'OR-free': or_free,
    'NAND-free': nand_free,
}


def tight(rels):
    """GKMP Definition 2.6: all relations share one of the three kinds."""
    return any(all(t(r) for r in rels) for t in KINDS.values())


def componentwise_subcube(r):
    """Every component is a subcube (closed under faithful building)."""
    n, m = r
    for comp in components(r):
        lo = hi = None
        a = min(comp)
        free = 0
        for p in comp:
            free |= p ^ a
        if len(comp) != 1 << bin(free).count('1'):
            return False
    return True


def subcube(r):
    return len(components(r)) <= 1 and componentwise_subcube(r)


# ----------------------------------------------------- faithful projections

@lru_cache(maxsize=None)
def connected_table(h):
    """CONN[f] is True when the set f of hidden settings (a mask over 2^h
    points) is empty or connected in the h-cube."""
    size = 1 << (1 << h)
    table = bytearray(size)
    for f in range(size):
        pts = [p for p in range(1 << h) if f >> p & 1]
        if not pts:
            table[f] = 1
            continue
        seen, todo = {pts[0]}, [pts[0]]
        while todo:
            q = todo.pop()
            for i in range(h):
                s = q ^ (1 << i)
                if f >> s & 1 and s not in seen:
                    seen.add(s)
                    todo.append(s)
        table[f] = int(len(seen) == len(pts))
    return table


def fibers(M, n, h):
    """Split a mask over n+h switches (visible first) into 2^n hidden masks."""
    size = 1 << n
    out = [0] * size
    for w in range(1 << h):
        chunk = (M >> (w * size)) & ((1 << size) - 1)
        a = 0
        while chunk:
            if chunk & 1:
                out[a] |= 1 << w
            chunk >>= 1
            a += 1
    return out


def projection(M, n, h):
    size = 1 << n
    low = (1 << size) - 1
    out = 0
    for w in range(1 << h):
        out |= (M >> (w * size)) & low
    return out


def faithful(M, n, h):
    """Return the visible relation mask if projecting the hidden switches
    away is faithful, otherwise None."""
    fib = fibers(M, n, h)
    table = connected_table(h)
    S = 0
    for a, f in enumerate(fib):
        if f:
            if not table[f]:
                return None
            S |= 1 << a
    for a, f in enumerate(fib):
        if f:
            for i in range(n):
                b = a ^ (1 << i)
                if b > a and fib[b] and not (f & fib[b]):
                    return None
    return S


def placements(r, V):
    """Masks over V switches of all copies of r on pairwise different switches."""
    k, m = r
    out = set()
    for vars_ in itertools.permutations(range(V), k):
        M = 0
        for p in range(1 << V):
            q = 0
            for j, v in enumerate(vars_):
                q |= (p >> v & 1) << j
            if m >> q & 1:
                M |= 1 << p
        out.add(M)
    return out


def language(rels, constants=True):
    """Close a list under fixing switches (when constants are allowed)."""
    out = set()
    for r in rels:
        out |= restrictions(r) if constants else {r}
    if constants:
        out |= {ZERO, ONE}
    return {r for r in out if r[0] >= 1}


def search(rels, target, hidden=2, limit=200000, constants=True):
    """Look for a faithful formula for target with at most `hidden` hidden
    switches. Returns (hidden, formula mask) or None. The formula mask is over
    target arity + hidden switches, visible first."""
    n, S = target
    lang = language(rels, constants)
    for h in range(hidden + 1):
        V = n + h
        gens = set()
        for r in lang:
            if r[0] <= V:
                gens |= placements(r, V)
        allM = (1 << (1 << V)) - 1
        gens.discard(allM)
        gens = sorted(gens)
        # keep only copies that leave every target setting a completion
        good = [g for g in gens if projection(g, n, h) & S == S]
        start = allM
        seen = {start}
        frontier = [start]
        while frontier:
            nxt = []
            for M in frontier:
                if faithful(M, n, h) == S:
                    return h, M
                for g in good:
                    M2 = M & g
                    if M2 != M and M2 not in seen and projection(M2, n, h) & S == S:
                        seen.add(M2)
                        nxt.append(M2)
                if len(seen) > limit:
                    return 'limit'
            frontier = nxt
    return None


def check_formula(M, n, h, S):
    return faithful(M, n, h) == S


if __name__ == '__main__':
    print(search([OR, NAND], IMP))


# ------------------------------------------------------------ closure and map

def ite(x, y, z):
    return y if x else z


TEST_OPS = {
    'and': AND, 'or': ORF, 'majority': MAJ, 'minority': MINORITY,
    'x or (y and not z)': (lambda x, y, z: x | (y & (1 - z)), 3),
    'x or (y and z)': (lambda x, y, z: x | (y & z), 3),
    'x and (y or not z)': (lambda x, y, z: x & (y | (1 - z)), 3),
    'x and (y or z)': (lambda x, y, z: x & (y | z), 3),
    'if x then y else z': (ite, 3),
    'at least 3 of 4': (lambda *a: int(sum(a) >= 3), 4),
    'at least 4 of 5': (lambda *a: int(sum(a) >= 4), 5),
    'at least 2 of 4': (lambda *a: int(sum(a) >= 2), 4),
    'at least 2 of 5': (lambda *a: int(sum(a) >= 2), 5),
}


def post_profile(r):
    """Which idempotent test operations preserve r. With constants this fixes
    the co-clone of r in Post's lattice for relations on at most three switches."""
    return frozenset(name for name, op in TEST_OPS.items() if preserves(r, op))


COMPONENT_OPS = {'and': AND, 'or': ORF, 'majority': MAJ, 'minority': MINORITY}


def profile(r):
    """Every closed property that r has. A faithful formula over relations
    that all have a property defines only relations with that property."""
    out = set('post ' + x for x in post_profile(r))
    out |= set('component ' + x for x, op in COMPONENT_OPS.items() if closed_on_components(r, op))
    if or_free(r):
        out.add('OR-free')
    if nand_free(r):
        out.add('NAND-free')
    if componentwise_subcube(r):
        out.add('componentwise subcube')
    if subcube(r):
        out.add('subcube')
    return frozenset(out)


def small_relations(max_arity=3):
    reps = set()
    for n in range(1, max_arity + 1):
        for m in range(1 << (1 << n)):
            reps.add(canon((n, m)))
    return sorted(reps)


def closure(rels, max_arity=3, hidden=2, limit=200000, constants=True, verbose=False):
    """All relations on at most max_arity switches (up to order) that a
    faithful formula with at most `hidden` hidden switches builds, where
    everything built so far may be used again. A lower bound for the kind.
    Stops early and returns 'top' once the clause x or y or z is built."""
    known = {canon(r) for r in language(rels, constants)}
    allowed = None
    changed = True
    while changed:
        changed = False
        props = set.intersection(*(set(profile(r)) for r in known)) if known else set()
        for t in small_relations(max_arity):
            if t in known or not props <= profile(t):
                continue
            res = search(sorted(known), t, hidden=hidden, limit=limit, constants=constants)
            if res and res != 'limit':
                known |= {canon(x) for x in language([t], constants)}
                changed = True
                if verbose:
                    print('built', t, 'with', res[0], 'hidden')
                if canon(OR3) in known:
                    return 'top', known
    return 'closed', known
