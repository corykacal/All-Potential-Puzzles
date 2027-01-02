import time
from itertools import combinations, permutations
def five_switches():
    """All classes of connected rules on five switches without a seven-of-eight block in which two walls
    cross and touch.  A setting is a number below 32.  Up to symmetry the walls belong to switches 0 and 1
    and touch at setting 0, so 0, 1, 2 are allowed and 3 is not."""
    cubes = []
    for s in combinations(range(5), 3):
        a, b, c = (1 << i for i in s)
        for v in range(32):
            if not v & (a | b | c):
                cubes.append(sum(1 << (v | x) for x in (0, a, b, c, a | b, a | c, b | c, a | b | c)))

    def fill(r):
        going = True
        while going:
            going = False
            for m in cubes:
                if (r & m) != m and ((r & m) ^ m) & (((r & m) ^ m) - 1) == 0:
                    r |= m
                    going = True
        return r

    def wall(r, i):
        """Settings with switch i off next to the wall of switch i at setting 0."""
        seen, todo = {0}, [0]
        while todo:
            v = todo.pop()
            for j in range(5):
                w = v ^ 1 << j
                if j != i and w not in seen and r >> w & 1 and r >> (w | 1 << i) & 1:
                    seen.add(w)
                    todo.append(w)
        return seen

    start = fill(0b111)
    seen, todo, found = {start}, [start], set()
    while todo:
        r = todo.pop()
        h, k = wall(r, 0), wall(r, 1)
        crosses = [v for v in h & k if r >> (v | 3) & 1]
        if crosses:
            found.add(r)
            more = [1 << (v ^ 1 << j) for v in range(32) if r >> v & 1 for j in range(5)]
        else:
            more = [1 << w | 1 << (w | 1) for v in h for w in (v ^ 1 << j for j in range(1, 5))]
            more += [1 << w | 1 << (w | 2) for v in k for w in (v ^ 1 << j for j in (0, 2, 3, 4))]
        for m in more:
            if r & m != m:
                q = fill(r | m)
                if not q >> 3 & 1 and q not in seen:
                    seen.add(q)
                    todo.append(q)
    maps = []
    for p in permutations(range(5)):
        q = [sum((v >> i & 1) << p[i] for i in range(5)) for v in range(32)]
        maps += [[1 << (x ^ f) for x in q] for f in range(32)]
    classes, done = [], set()
    for r in sorted(found):
        if r not in done:
            places = [v for v in range(32) if r >> v & 1]
            done.update(sum(m[v] for v in places) for m in maps)
            classes.append(places)
    return classes, len(found), len(seen)
if __name__=='__main__':
    t=time.time(); c,f,s=five_switches(); print(len(c),f,s,round(time.time()-t,2))
    # compare with the C++ list
    import subprocess
    codes={int(x) for x in open('mixed5.txt')}
    maps=[]
    for p in permutations(range(5)):
        q=[sum((v>>i&1)<<p[i] for i in range(5)) for v in range(32)]
        maps+=[[1<<(x^g) for x in q] for g in range(32)]
    print({min(sum(m[v] for v in r) for m in maps) for r in c}==codes, sorted(len(r) for r in c)[:5], max(len(r) for r in c))
