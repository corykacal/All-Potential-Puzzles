# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
p='lab/classic_rod_boxes.py'; t=open(p,encoding='utf-8').read()
new='''# ---- one setting for each position ------------------------------------------------------------

def small_codes(graph, root, n):
    """All ways to give each position one setting of n plates so that two settings differ in one plate
    exactly when the positions are one move apart. The root gets 0 and plates are numbered as used."""
    order, parent, at = [root], {root: root}, {root: 0}
    for p in order:
        for q in sorted(graph[p]):
            if q not in parent:
                parent[q] = p
                order.append(q)

    def go(i, used):
        if i == len(order):
            yield dict(at)
            return
        p = order[i]
        for d in range(min(n, used + 1)):
            x = at[parent[p]] ^ 1 << d
            if all(x != y and ((x ^ y).bit_count() == 1) == (q in graph[p]) for q, y in at.items()):
                at[p] = x
                yield from go(i + 1, max(used, d + 1))
                del at[p]
    return go(1, 0)


def fits(settings, n):
    """Can rules that read at most three plates forbid exactly the other settings?"""
    threes = [sum(1 << i for i in c) for c in combinations(range(n), 3)]
    seen = {m: {s & m for s in settings} for m in threes}
    return all(x in settings or any(x & m not in seen[m] for m in threes) for x in range(1 << n))


def fewest_rules(settings, n):
    """A shortest list of rules on at most three plates that leaves exactly these settings, by an
    integer program (needs scipy). None when there is no such list."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    settings, rules, kills = set(settings), [], []
    bad = [x for x in range(1 << n) if x not in settings]
    for k in (1, 2, 3):
        for c in combinations(range(n), k):
            m = sum(1 << i for i in c)
            seen = {s & m for s in settings}
            for v in {x & m for x in bad} - seen:
                rules.append([(i, 1 - (v >> i & 1)) for i in c])
                kills.append([x & m == v for x in bad])
    if not fits(settings, n):
        return None
    table = np.unique(np.array(kills, float).T, axis=0)
    best = milp(np.ones(len(rules)), constraints=LinearConstraint(table, 1, np.inf),
                integrality=np.ones(len(rules)), bounds=Bounds(0, 1))
    assert best.status == 0, best.message
    return [rules[i] for i in np.nonzero(best.x > .5)[0]]


def smallest(box, most=8):
    """Fewest plates with one setting for each position, and then the fewest rods over all such codes.
    Returns plates, number of codes, rods, one best rule list and its code."""
    for n in range(2, most + 1):
        codes = {frozenset(c.values()): c for c in small_codes(box.graph, box.start, n)}
        found = [(fewest_rules(s, n), c) for s, c in codes.items() if fits(s, n)]
        if found:
            rules, code = min(found, key=lambda f: len(f[0]))
            return n, len(codes), len(rules), rules, [code[p] for p in sorted(box.graph)]
    return None


def small(box, rules, code):
    """The same puzzle in a code with one setting for each position, listed in sorted order."""
    names = "abcdefg"[:max(code).bit_length()]
    back = dict(zip(code, sorted(box.graph)))
    return Box(box.name, " ".join(names), rules.split(", "),
               lambda s: back[sum(s[c] << i for i, c in enumerate(names))], box.graph, box.start, box.goal)


def half22():
    """The 12 positions of the 2 by 2 tiles that can be reached, a single ring."""
    box = slide22()
    box.graph = grow([box.start], box.graph.get)
    box.name = "Sliding tiles, 2 by 2, one half"
    return box


def railway():
    """Two engines on a Y of track swap places. Places 1, 2, 3 are the arms and 0 is the junction.
    The 12 positions form a single ring, as for the 2 by 2 tiles."""
    def steps(p):
        for i in (0, 1):
            for q in (1, 2, 3) if p[i] == 0 else (0,):
                if q != p[1 - i]:
                    yield (q, p[1]) if i == 0 else (p[0], q)
    return Box("Two engines on a Y", "", [], None, grow([(1, 2)], steps), (1, 2), lambda p: p == (2, 1))


'''
t=t.replace("BOXES = {",new+"BOXES = {",1)
open(p,'w',encoding='utf-8',newline='\n').write(t)
