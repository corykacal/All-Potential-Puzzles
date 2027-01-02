import sys, random
sys.path.insert(0, '/home/user/swarm/planar_part/lab')
import planar_part as pp
m = pp.Machine(pp.three_rooms(), pp.Star())
rim = {((0, 0), (1, 0)), ((3, 0), (4, 0)), ((0, 3), (0, 4))}
lines = {0: {((1, 0), (1, 1)), ((2, 0), (2, 1)), ((3, 0), (3, 1))},
         1: {((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 3), (1, 3))},
         2: {((3, 1), (4, 1)), ((3, 2), (4, 2)), ((3, 3), (4, 3)), ((3, 3), (3, 4)), ((2, 3), (2, 4)), ((1, 3), (1, 4))}}
def red(p, q):
    (a, c), (b, d) = sorted((p, q), key=lambda z: z[0]) if p[1] == q[1] else (p, q)
    if c != d: return 0
    return int((a, b) in rim or (c != "home" and c[1] == 2 and (a, b) in lines[c[0]]))
code = {"home": 0}
for a in range(3): code[a, 1], code[a, 2] = 2*a+1, 2*a+2
faces = []
for q in m.cells[2]:
    es = [m.ends(f) for _, f in m.boundary(q)]
    path = [es[0][0], es[0][1]]; left = es[1:]
    while len(path) < 4:
        for k, (a, b) in enumerate(left):
            if path[-1] in (a, b):
                path.append(b if path[-1] == a else a); left.pop(k); break
    faces.append(path)
def lift(path, b):
    out = [(path[0], b)]
    for p, q in zip(path, path[1:]): b ^= red(p, q); out.append((q, b))
    return out
F = [tuple(lift(f, b)) for f in faces for b in (0, 1)]
base = (2, 2)
ring = [(2,2),(1,2),(0,2),(0,1),(0,0),(1,0),(2,0),(2,1),(2,2)]
lap = [(x, "home") for x in ring]
curve = lift(lap + lap[1:], 0)
assert curve[0] == curve[-1]
edges = lambda f: {frozenset((f[i], f[(i+1) % 4])) for i in range(4)}
cut = {frozenset(e) for e in zip(curve, curve[1:])}
byedge = {}
for f in F:
    for e in edges(f): byedge.setdefault(e, []).append(f)
def side(f):
    seen, st = {f}, [f]
    while st:
        g = st.pop()
        for e in edges(g) - cut:
            for h in byedge[e]:
                if h not in seen: seen.add(h); st.append(h)
    return seen
s1 = side(byedge[next(iter(cut))][0]); s2 = side(byedge[next(iter(cut))][1])
print(len(s1), len(s2), len(F))
def shell(region, seed):
    rng = random.Random(seed)
    region = set(region); walk = list(curve); ops = []; longest = 0
    while region:
        longest = max(longest, len(walk))
        pos = {v: i for i, v in enumerate(walk[:-1])}
        n = len(walk) - 1
        best = []
        for f in region:
            on = [v in pos for v in f]
            E = [frozenset((f[i], f[(i+1) % 4])) for i in range(4)]
            W = {frozenset((walk[i], walk[i+1])) for i in (pos[v] for v in f if v in pos)} | {frozenset((walk[pos[v]-1] if pos[v] else walk[-2], v)) for v in f if v in pos}
            k = sum(e in W for e in E)
            if k == 0: continue
            if k < 4 and sum(on) != k + 1: continue
            if len(region) == 1:
                best.append((0, rng.random(), k, f, 0)); continue
            if k == 4: continue
            # starting index of arc in walk direction
            idx = sorted(pos[v] for v in f if v in pos)
            if idx[-1] - idx[0] == k: start = idx[0]
            elif 0 in idx:   # arc must end at the base, which is the last entry
                jdx = sorted((i if i else n) for i in idx)
                if jdx[-1] - jdx[0] != k: continue
                start = jdx[0]
            else: continue
            best.append((-k, rng.random(), k, f, start))
        if not best: return None
        _, _, k, f, i = min(best)
        if len(region) == 1:
            assert n == 4
            p, d, e, g, _ = walk
            ops += [("sq", 0, g), ("cut", 1, None), ("cut", 0, None)]
            return ops, longest
        ring = list(f); a = walk[i]; b = walk[i+k]
        j = ring.index(a)
        if k < 3 or True:
            nxt = walk[i+1]
            other = ring[j+1:] + ring[:j]
            if other[0] == nxt: other = other[::-1]
            # other now starts at the neighbor of a not on the walk
        if k == 1:
            d, e = other[0], other[1]
            ops += [("add", i, d), ("sq", i+1, e)]
            walk[i+1:i+1] = [d, e]
        elif k == 2:
            ops += [("sq", i, other[0])]
            walk[i+1] = other[0]
        else:
            ops += [("sq", i+1, a), ("cut", i, None)]
            del walk[i+1:i+3]
        region.discard(f)
    return None
bestops = None
for reg in (s1, s2):
    for seed in range(60):
        r = shell(reg, seed)
        if r and (bestops is None or len(r[0]) < len(bestops[0])): bestops = r
print(len(bestops[0]), bestops[1])
def nat(v):
    (x, y), c = v[0]
    return f"⟨{x},{y},{code[c]}⟩"
out = []
for op, i, v in bestops[0]:
    out.append(f".{op} {i} {nat(v)}" if v else f".{op} {i}")
open('/home/user/swarm/planar_part/scratch/ops.txt', 'w').write(",\n  ".join(", ".join(out[k:k+5]) for k in range(0, len(out), 5)))
