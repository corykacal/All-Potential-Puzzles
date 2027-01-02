# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import itertools, sys, time
def code(x): return sum(b << i for i, b in enumerate(x))
def positions(n): return [tuple((m >> i) & 1 for i in range(n)) for m in range(2**n)]
def table(R, n, L):
    out = {i: {} for i in range(n)}
    H = 2*(2**n-1)
    gates = {i: set() for i in range(n)}
    for x in R:
        for i in range(n):
            if x[i]:
                y = x[:i]+(0,)+x[i+1:]
                if y in R: gates[i].add((2*code(x), 2*code(y)))
    def Open(i, d, Y, Z):
        if Z > Y: return False
        if d == 0 and any(Y == 2*code(x) and not x[i] for x in R): return True
        if d == -L and any(Y == 2*code(x) and x[i] for x in R): return True
        if d == 1 and any(Z == 2*code(y) and not y[i] for y in R): return True
        if d == 1-L and any(Z == 2*code(y) and y[i] for y in R): return True
        return -L < d < 1 and (Y, Z) in gates[i]
    return Open, gates, H
def connected(C):
    C = set(C); st = [next(iter(C))]; seen = {st[0]}
    while st:
        x, y, z = st.pop()
        for q in ((x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1)):
            if q in C and q not in seen: seen.add(q); st.append(q)
    return len(seen) == len(C)
def build(n, L):
    H = 2*(2**n-1); F = 2*H+3; P = [(L+2)*i+3 for i in range(n)]; E = (L+2)*n+2
    def room(x, y, z):
        ay, az = abs(y), abs(z)
        if 0 <= x <= E+2 and ay <= H and az <= H: return True
        if 2 <= x <= E and ay <= 2*H+2 and az <= 2*H+2: return True
        for i in range(n):
            if P[i] <= x <= P[i]+L and ((ay <= F and az <= F) or (y == F+1 and i-n <= z <= i)): return True
        return False
    rings = []
    for i in range(n):
        r = {(P[i], y, z) for y in range(-F, F+1) for z in range(-F, F+1) if abs(y) == F or abs(z) == F or (y == 0 and abs(z) >= H+2) or (z == 0 and abs(y) >= H+2)}
        r |= {(P[i], F+1, z) for z in range(i-n, i+1)}
        rings.append(r)
    return H, F, P, E, room, rings
def shaft(R, n, L, H, P, E):
    Open, gates, _ = table(R, n, L)
    S = {(x, y, z) for x in range(E+2) for y in range(-H, 1) for z in range(-H, 1)}
    for i in range(n):
        for d in range(-L, 2):
            x = P[i]-d
            if d != 1 and d != 1-L:
                for y in range(-H, 1):
                    for z in range(1, H+3):
                        if not any(Open(i, d, -y, w) for w in range(max(0, H+2-z), H+1)): S.add((x, y, z))
                    if d != -L:
                        for (gy, w) in gates[i]:
                            if gy == -y: S |= {(x, y, z) for z in range(-H-1-w, -H)}
            else:
                for z in range(-H, 1):
                    for y in range(-2*H-2, -H):
                        if not any(Open(i, d, w, -z) for w in range(0, -H-2-y+1)): S.add((x, y, z))
                    if d == 1-L:
                        for (w, gz) in gates[i]:
                            if gz == -z: S |= {(x, y, z) for y in range(1, H+2-w)}
    return S, Open
def apart(A, a, B, b):
    dx, dy, dz = a[0]-b[0], a[1]-b[1], a[2]-b[2]
    if len(A) > len(B): return not any((x-dx, y-dy, z-dz) in A for x, y, z in B)
    return not any((x+dx, y+dy, z+dz) in B for x, y, z in A)
def check(n, L, Rs):
    H, F, P, E, room, rings = build(n, L)
    N = max(F+3, E+4); B = range(-N, N+1)
    cells = {(x, y, z) for x in range(-1, E+4) for y in range(-F-2, F+3) for z in range(-F-2, F+3) if room(x, y, z)}
    fit = lambda C, p: all((x+p[0], y+p[1], z+p[2]) in cells for x, y, z in C)
    for i in range(n):
        ok = {(x, y, z) for x in range(-E, E+1) for y in (-2, -1, 0, 1, 2) for z in range(-n-2, n+3) if fit(rings[i], (x, y, z))}
        assert ok == {(s, 0, 0) for s in range(L+1)}, (i, ok)
        assert connected(rings[i])
    # halves of the walls: free ways up and down, and connected (only near the room, the rest of the block is solid)
    block = {(x, y, z) for x in range(-2, E+5) for y in range(-F-3, F+4) for z in range(-F-3, F+4)} - cells
    assert connected(block) and connected({c for c in block if c[2] <= 0}) and connected({c for c in block if c[2] >= 1})
    for (x, y, z) in cells:
        if z > 1: assert (x, y, z-1) in cells
        if z < 0: assert (x, y, z+1) in cells
    for R in Rs:
        S, Open = shaft(R, n, L, H, P, E)
        assert connected(S)
        ok = {(x, y, z) for x in (-1, 0, 1, 2) for y in range(-1, H+2) for z in range(-1, H+2) if fit(S, (x, y, z))}
        assert ok == {(x, y, z) for x in (0, 1) for y in range(H+1) for z in range(H+1)}, sorted(ok)[:4]
        by = {}
        for c in S: by.setdefault(c[0], set()).add(c)
        def free(i, p, q):  # ring i at p, shaft at q
            x = P[i]+p[0]-q[0]
            return apart(rings[i], p, by.get(x, set()), q)
        for i in range(n):
            for X in (0, 1):
                for s in range(L+1):
                    for Y in range(H+1):
                        for Z in range(H+1):
                            assert free(i, (s, 0, 0), (X, Y, Z)) == Open(i, X-s, Y, Z), (R, i, X, s, Y, Z)
        for i in range(n):  # service height
            for X in range(-E-3, E+4): assert free(i, (0, 0, 0), (X, H+1, -1))
        for x in R:
            Y1 = 2*code(x)
            for i in range(n):
                if x[i] == 0:
                    way = [(0, 0, 0), (-1, 0, 0)] + [(-1, -k, 0) for k in range(1, H+1-Y1+1)] + [(-1, Y1-H-1, k) for k in range(1, Y1+2)]
                else:
                    way = [(L, 0, k) for k in range(0, Y1+2)] + [(L, -k, Y1+1) for k in range(1, H+1-Y1+1)]
                assert way[-1][1:] == (Y1-H-1, Y1+1)
                for p in way: assert free(i, p, (0, Y1, Y1)), (R, x, i, p)
    print("n", n, "L", L, "rules", len(Rs), "ok")
t = time.time()
for n, L in ((1, 2), (1, 3), (1, 4), (2, 2), (2, 3)):
    pos = positions(n)
    Rs = [set(c) for k in range(len(pos)+1) for c in itertools.combinations(pos, k)]
    check(n, L, Rs)
print(round(time.time()-t, 1), "s")
