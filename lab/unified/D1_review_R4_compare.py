"""Referee R4. Criterion (*) of D1 against the repo's criteria (d<=3: lab/exit_links.py, d=4: bridge_atlas.md
condition 4, reimplemented here by a different group computation) and against D2 Theorem 1(a),(b)."""
import importlib.util, random, sys, time
from D1_review_R4_criterion import *
from D1_review_R4_examples import *
LAB = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','exit_links.py')
spec = importlib.util.spec_from_file_location("repo_exit_links", LAB); repo = importlib.util.module_from_spec(spec); spec.loader.exec_module(repo)

def order_group(L, T=frozenset()):
    """pi_1(|L| minus |T|), T a down-closed set of faces: order complex of the remaining faces.
    Generators a<b, relators a<b<c. Independent of the dual-complex computation."""
    l = dim(L); P = [s for k in range(1, l+2) for s in faces(L, k) if s not in T]; S = set(P)
    up = {a: [] for a in P}
    for b in P:
        for k in range(1, len(b)):
            for a in combinations(sorted(b), k):
                a = fs(a)
                if a in S: up[a].append(b)
    nb = {a: set() for a in P}
    for a in P:
        for b in up[a]: nb[a].add(b); nb[b].add(a)
    seen, todo, tree = {P[0]}, [P[0]], set()
    while todo:
        a = todo.pop()
        for b in nb[a]:
            if b not in seen: seen.add(b); todo.append(b); tree.add((a, b) if a < b else (b, a))
    num = {}
    for a in P:
        for b in up[a]:
            if (a, b) not in tree: num[(a, b)] = len(num)+1
    rel = []
    for a in P:
        for b in up[a]:
            for c in up[b]:
                w = [num.get((a, b), 0), num.get((b, c), 0), -num.get((a, c), 0)]
                rel.append([x for x in w if x])
    return len(seen) == len(P), len(num), rel

def edge_group(F, keep):
    """Edge-path group of the full subcomplex of F on the vertex set `keep`."""
    V = sorted(keep); E = [e for e in faces(F, 2) if e <= keep]; Tt = [t for t in faces(F, 3) if t <= keep]
    nb = {v: [] for v in V}
    for e in E:
        a, b = e; nb[a].append(b); nb[b].append(a)
    seen, todo, tree = {V[0]}, [V[0]], set()
    while todo:
        a = todo.pop()
        for b in nb[a]:
            if b not in seen: seen.add(b); todo.append(b); tree.add(fs([a, b]))
    num = {e: i+1 for i, e in enumerate(e for e in E if e not in tree)}
    g = lambda a, b: num.get(fs([a, b]), 0)*(1 if a < b else -1)
    rel = []
    for t in Tt:
        a, b, c = sorted(t); rel.append([x for x in (g(a, b), g(b, c), g(c, a)) if x])
    return len(seen) == len(V), len(num), rel

def surface_type(F):
    """sphere / disk / projective / other / bad for a 2-complex."""
    if not connected(F) or any(len(f) != 3 for f in F): return "bad"
    e = defaultdict(int)
    for f in F:
        for c in combinations(sorted(f), 2): e[c] += 1
    if max(e.values()) > 2: return "bad"
    for v in {v for f in F for v in f}:
        if not connected(link(F, fs([v]))): return "bad"
    chi = len({v for f in F for v in f}) - len(e) + len(F); closed = min(e.values()) == 2
    return {(2, True): "sphere", (1, False): "disk", (1, True): "projective"}.get((chi, closed), "other")

def bridge4(K):
    """Condition 4 of bridge_atlas.md for a four-complex."""
    K = cx(K); assert dim(K) == 4
    if any(len(f) != 5 for f in K): return False, "not pure"
    r = defaultdict(int)
    for f in K:
        for v in f: r[f-{v}] += 1
    if max(r.values()) > 2: return False, "ridge"
    for v in sorted({v for f in K for v in f}):
        L = link(K, fs([v]))
        if not connected(L): return False, "vertex link disconnected"
        types = {u: surface_type(link(L, fs([u]))) for u in {u for f in L for u in f}}
        if not set(types.values()) <= {"sphere", "disk", "projective"}: return False, "vertex link not an allowed 3-manifold"
        tips = {u for u, t in types.items() if t == "projective"}; k = max(types)+1
        while True:                          # separate adjacent tips, then the rest is a full subcomplex
            bad = next((e for e in faces(L, 2) if e <= tips), None)
            if bad is None: break
            L = stellar(L, bad, k); k += 1
        conn, n, rel = edge_group(L, {u for f in L for u in f} - tips); assert conn
        ok, why = finite(n, rel)
        if ok is None: return None, why
        if not ok: return False, f"vertex {v}: {why}"
    return True, "ok"

def d2_test(K, rng, tries=4):
    """D2 Theorem 1(a),(b) at every face for T empty, T the full skeleton, and random subcomplexes T."""
    K = cx(K); d = dim(K); n = 0
    for size in range(d-1, 0, -1):
        for s in faces(K, size):
            L = link(K, s); l = dim(L); c = l+1
            if c < 3:
                if not connected(L): return False, n
                continue
            low = [t for k in range(1, l-1) for t in faces(L, k)]
            for a in range(tries):
                if a == 0: T = set()
                elif a == 1: T = set(low)
                else:
                    top = [t for t in low if rng.random() < .4]
                    T = {fs(x) for t in top for k in range(1, len(t)+1) for x in combinations(sorted(t), k)}
                conn, m, rel = order_group(L, T); ok, why = finite(m, rel); n += 1
                if not conn or ok is False: return False, n
                if ok is None: return None, n
                if a >= 1 and not low: break
    return True, n

if __name__ == "__main__":
    t0 = time.time(); rng = random.Random(4)
    # A. every simplicial complex on at most five vertices (antichains), connected, dimension <= 3
    faces5 = [fs(c) for k in range(1, 6) for c in combinations(range(5), k)]
    def antichains(i, cur):
        if i == len(faces5): yield list(cur); return
        yield from antichains(i+1, cur)
        f = faces5[i]
        if not any(f < g or g < f for g in cur): cur.append(f); yield from antichains(i+1, cur); cur.pop()
    n = y = 0
    for F in antichains(0, []):
        if not F or dim(F) > 3 or not connected(F): continue
        a, b = star(F)[0], repo.classify(F) == "yes"; n += 1; y += b
        assert a is b, (F, star(F), repo.classify(F))
    print(f"A. all connected complexes on <=5 labelled vertices, dim<=3: {n} agree ({y} positive) [{time.time()-t0:.0f}s]", flush=True)
    # B. every pure three-complex on six vertices
    tets = [fs(c) for c in combinations(range(6), 4)]; n = y = 0
    for m in range(1, 1 << 15):
        F = [tets[i] for i in range(15) if m >> i & 1]
        if not connected(F): continue
        a, b = star(F)[0], repo.classify(F) == "yes"; n += 1; y += b
        assert a is b, (F, star(F), repo.classify(F))
    print(f"B. all connected pure 3-complexes on 6 labelled vertices: {n} agree ({y} positive) [{time.time()-t0:.0f}s]", flush=True)
    # C. named three-complexes
    print("C. d=3, criterion (*) against lab/exit_links.py")
    surf = {"S2": sphere(2), "RP2": rp2(), "T2": torus7(), "Klein": klein(4), "disk": cone(circle(5)), "Moebius": moebius5(), "annulus": annulus()}
    for name, S in surf.items():
        for op, f in (("cone", cone), ("suspension", suspension)):
            K = f(S); a = star(K); b = repo.classify(K); print(f"   {op:10s} {name:8s} (*): {str(a[0]):5s} repo: {b:20s} {a[1]}")
            assert a[0] is (b == "yes")
    print(f"[{time.time()-t0:.0f}s]")
