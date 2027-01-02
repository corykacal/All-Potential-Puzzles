"""Straight pulls: which orders can connected parts follow?

python3 -B lab/apart/straight_pulls.py            all checks, about a minute
python3 -B lab/apart/straight_pulls.py levels     the construction for three levels
python3 -B lab/apart/straight_pulls.py orders     small orders in the plane and for blocks
python3 -B lab/apart/straight_pulls.py circles    blocks that block each other in a circle

A part is a set of unit cubes (x, y, z). Direction d is one of six unit vectors.
See research/apart/simplest_parts.md for the statements.
"""
import itertools, random, sys

DIRS = [(1,0,0),(0,1,0),(0,0,1),(-1,0,0),(0,-1,0),(0,0,-1)]
NEAR = DIRS

def connected(cells):
    cells = set(cells); todo = [next(iter(cells))]; seen = set(todo)
    while todo:
        c = todo.pop()
        for d in NEAR:
            e = (c[0]+d[0], c[1]+d[1], c[2]+d[2])
            if e in cells and e not in seen: seen.add(e); todo.append(e)
    return len(seen) == len(cells)

def ahead(parts, d):
    """ahead[p] = set of q with a cube in front of a cube of p in direction d"""
    k = next(i for i in range(3) if d[i]); s = d[k]; lines = {}
    for p, cells in enumerate(parts):
        for c in cells: lines.setdefault(c[:k]+c[k+1:], []).append((s*c[k], p))
    out = [set() for _ in parts]
    for line in lines.values():
        line.sort()
        for i, (_, p) in enumerate(line):
            for _, q in line[i+1:]:
                if q != p: out[p].add(q)
    return out

def three_levels(levels, before):
    """levels[p] in 1, 2, 3; before = set of pairs (q, p) with q before p. Returns parts and frame."""
    n = len(levels); parts = []
    for p in range(n):
        if levels[p] == 3: c = {(0,p,1),(0,p,2)}
        elif levels[p] == 2:
            c = {(n+1+p,y,0) for y in range(n)}
            c |= {(n+1+p,r,1) for r in range(n) if levels[r] == 3 and (p,r) in before}
        else:
            Y = 2*n-1-p
            c = {(p+1,y,3) for y in range(Y+1)} | {(x,Y,3) for x in range(p+1,2*n+1)}
            c |= {(p+1,r,2) for r in range(n) if levels[r] == 3 and (p,r) in before}
            c |= {(n+1+r,Y,z) for r in range(n) if levels[r] == 2 and (p,r) in before for z in range(3)}
        parts.append(c)
    frame = {(x,y,z) for x in range(-1,2*n+2) for y in range(-1,2*n+1) for z in range(-1,4)
             if x == -1 or y == -1 or z == -1 or (x == 0 and z == 3 and y < n) or (x == 0 and y == n)
             or (x == 2*n+1 and (z == 0 or y >= n)) or (y == 2*n and 1 <= x <= n)
             or (z == 3 and x > n and y < n)}
    return parts, frame

def check_levels():
    random.seed(1); tried = 0
    cases = []
    for n in range(1,5):
        for lev in itertools.product((1,2,3), repeat=n):
            pairs = [(q,p) for q in range(n) for p in range(n) if lev[q] < lev[p]]
            for bits in range(1 << len(pairs)):
                cases.append((lev, {pairs[i] for i in range(len(pairs)) if bits >> i & 1}))
    for _ in range(300):
        n = random.randint(5,12); lev = [random.randint(1,3) for _ in range(n)]
        cases.append((lev, {(q,p) for q in range(n) for p in range(n) if lev[q] < lev[p] and random.random() < .5}))
    for lev, rel in cases:
        # any relation that goes up in levels is allowed, transitive or not
        n = len(lev); parts, frame = three_levels(lev, rel); every = parts+[frame]
        assert all(connected(c) for c in every)
        assert sum(map(len, every)) == len(set().union(*every))
        for d in DIRS:
            b = ahead(every, d)
            for p in range(n):
                if d == DIRS[3-lev[p]]: assert b[p] == {q for q in range(n) if (q,p) in rel}, (lev,rel,p,b[p])
                else: assert n in b[p]
        tried += 1
    print("three levels:", tried, "orders built, every part free in exactly one direction exactly after the parts before it")
