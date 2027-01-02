"""A candidate for the joint of FallingLatch with the two plates of latchBox, checked by search.
Only the chambers of the latch plate (number L) and of the button plate (number L+1) are built, in the
coordinates of PlatesOnRods.lean, without rods and with a narrow strip along x. Two parts are added:
a pawl over the wall and a lifter in the wall between the two chambers. Only the pawl falls."""
from itertools import combinations
def test(N):
    L, P = N*N + N, N*N + 3*N - 4
    top = 3 + P - L                      # top row of the latch plate, 2N-1
    assert top == 2*N - 1
    X = range(-2, 2); x0 = 0
    room = {(x,y,z) for i in (L, L+1) for x in X for y in (3*i+1, 3*i+2) for z in range(-1, 4 + P - i)}
    latch = {(x, 3*L+1, z) for x in X for z in range(-1, top+1)}
    button = {(x, 3*L+4, z) for x in X for z in range(-1, top)} - {(x0, 3*L+4, top-2)}   # a notch
    pawl = {(x0, 3*L+1, top+k) for k in (0,1,2)} | {(x0, 3*L+k, top+2) for k in (2,3,4)}
    lift = {(x0, 3*L+4, top-2)} | {(x0, 3*L+3, top+k) for k in (-2,-1,0,1)}
    up = lambda C: {(x,y,z+1) for x,y,z in C}
    room |= pawl | up(pawl) | lift | up(lift)
    shapes = [latch, button, lift, pawl]
    def ok(a):
        seen = set()
        for C, (dx,dy,dz) in zip(shapes, a):
            D = {(x+dx, y+dy, z+dz) for x,y,z in C}
            if not D <= room or D & seen: return False
            seen |= D
        return True
    def fall(a):
        while True:
            x,y,z = a[3]; b = a[:3] + ((x,y,z-1),)
            if not ok(b): return a
            a = b
    start = fall(((0,0,0), (0,0,0), (0,0,0), (0,0,1)))
    assert ok(start)
    dirs = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    got, todo, edges = {start}, [start], set()
    while todo:
        a = todo.pop()
        for d in dirs:
            for m in range(1, 5):
                for S in combinations(range(4), m):
                    if S == (3,): continue       # the hand does not touch the pawl alone
                    b = tuple(tuple(p+q for p,q in zip(a[i], d)) if i in S else a[i] for i in range(4))
                    if ok(b):
                        b = fall(b); edges.add((a, b))
                        if b not in got: got.add(b); todo.append(b)
    name = lambda a: (a[0][1], a[1][1], a[2][2])      # latch in, button in, lifter up
    assert len({name(a) for a in got}) == len(got)
    proj = {(name(a)[:2], name(b)[:2]) for a, b in edges if name(a)[:2] != name(b)[:2]}
    law = {((l,b),(k,c)) for l in (0,1) for b in (0,1) for k in (0,1) for c in (0,1)
           if (l != k) + (b != c) == 1 and not (l == 1 and k == 0 and b == 0)}
    both = {((l,b),(1-l,1-b)) for l in (0,1) for b in (0,1)}
    return sorted((name(a), a[3]) for a in got), sorted((name(a), name(b)) for a, b in edges if a != b), proj - both == law, sorted(proj & both)
for N in (3, 4, 5):
    rest, edges, same, both = test(N)
    print('N =', N, 'places (latch in, button in, lifter up) and shift of the pawl:', rest)
    print('  changes:', edges)
    print('  single changes of the two plates are exactly those of Latch:', same, ' double changes by one push:', both)
