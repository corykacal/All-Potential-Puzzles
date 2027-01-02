# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# Rooms and pages for a finite presentation. Letters are (generator, sign). Tests: coset enumeration and counting maps into small groups.
import itertools, sys
def build(s, rels):
    L = [l for r in rels for l in r]
    n = 2*s + len(L)
    pages = [[]] + [[2*g, 2*g+1] for g in range(s)]
    pages += [[2*g+1 if e else 2*g, 2*s+i] for i,(g,e) in enumerate(L)]
    k = 2*s
    for r in rels: pages.append(list(range(k, k+len(r)))); k += len(r)
    m = len(pages)-1
    assert m == s + len(L) + len(rels)
    for P in pages: assert all(a < b for a,b in zip(P,P[1:])) and all(q < n for q in P)
    S = lambda j,q: q in pages[j]
    return n, m, S, pages
def relwords(n, m, S): return [[(q,True) for q in range(n) if S(j,q)] for j in range(m+1)]
def coset(s, rels, limit=4000):           # plain Todd-Coxeter over the trivial subgroup (HLT with lookahead free version)
    gens = [(g,e) for g in range(s) for e in (True,False)]
    T = [dict()]; p = [0]
    def find(a):
        while p[a] != a: p[a] = p[p[a]]; a = p[a]
        return a
    def merge(a,b):
        q = [(a,b)]
        while q:
            a,b = q.pop(); a,b = find(a),find(b)
            if a == b: continue
            if a > b: a,b = b,a
            p[b] = a
            for x,c in list(T[b].items()):
                c = find(c); y = (x[0], not x[1])
                if T[c].get(y) is not None and find(T[c][y]) in (a,b): T[c][y] = a
                if x in T[a]: q.append((T[a][x], c))
                else: T[a][x] = c
                if y in T[c]: q.append((T[c][y], a))
                else: T[c][y] = a
            T[b] = {}
    def step(a,x,make=True):
        a = find(a)
        if x in T[a]: return find(T[a][x])
        if not make: return None
        T.append({}); p.append(len(p)); b = len(p)-1
        T[a][x] = b; T[b][(x[0], not x[1])] = a; return b
    i = 0
    while i < len(T):
        if find(i) == i:
            for r in rels:
                if find(i) != i: break
                if not r: continue
                a = i
                for x in r[:-1]: a = step(a,x)
                a = find(a); x = r[-1]; b = find(i)
                if x in T[a]: merge(T[a][x], b)
                else:
                    y = (x[0], not x[1])
                    if y in T[b]: merge(T[b][y], a)
                    else: T[a][x] = b; T[b][y] = a
            if find(i) == i:
                for x in gens: step(i,x)
        i += 1
        if sum(1 for k in range(len(p)) if p[k]==k) > limit: return None
    return sum(1 for k in range(len(p)) if find(k)==k)
def perms(k): return list(itertools.permutations(range(k)))
mul = lambda a,b: tuple(b[i] for i in a)
def inv(a):
    r = [0]*len(a)
    for i,x in enumerate(a): r[x] = i
    return tuple(r)
def homs(n, rels, G):                     # number of ways to give elements of G that satisfy every relation
    one = tuple(range(len(G[0]))); last = [max([l[0] for l in r], default=-1) for r in rels]
    def go(k, v):
        if k == n: return 1
        t = 0
        for g in G:
            v.append(g); ok = True
            for r,z in zip(rels,last):
                if z == k:
                    a = one
                    for (q,e) in r: a = mul(a, v[q] if e else inv(v[q]))
                    if a != one: ok = False; break
            if ok: t += go(k+1, v)
            v.pop()
        return t
    return go(0, [])
W = lambda t: [("abcdefgh".index(c.lower()), c.islower()) for c in t]
tests = {"trivial":(0,[]), "trivial, empty relation":(0,[""]), "Z2":(1,["aa"]), "Z3":(1,["AAA"]), "Z6 as two":(2,["aa","bbb","abAB"]), "S3":(2,["aa","bbb","abab"]), "Q8":(2,["aaBB","Babab"[:0]+"Baba"]),
 "D5":(2,["aa","bb","ababababab"]), "A4":(2,["aaa","bbb","abab"]), "S4":(2,["aa","bbb","abababab"]), "A5":(2,["aa","bbb","ababababab"]), "Higman-like trivial":(2,["abAB"+"B","baBA"+"A"]), "one generator twice":(1,["a","a"]), "trivial by aA":(1,["aA","a"])}
for name,(s,rs) in tests.items():
    rels = [W(r) for r in rs]; n,m,S,pages = build(s,rels); R = relwords(n,m,S)
    a,b = coset(s,rels), coset(n,R)
    G = perms(3); h = homs(s,rels,G), homs(n,R,G)
    print("%-26s rooms %2d pages 0..%2d  orders %s %s  maps to S3 %s" % (name,n,m,a,b,h)); assert a == b and h[0] == h[1]
for name,(s,rs) in {"free on two":(2,[]), "free abelian":(2,["abAB"]), "Klein bottle":(2,["abAb"]), "trefoil":(2,["aaBBB"]), "surface of genus 2":(4,["abABcdCD"])}.items():
    rels = [W(r) for r in rs]; n,m,S,pages = build(s,rels); R = relwords(n,m,S); G = perms(3); h = homs(s,rels,G), homs(n,R,G)
    print("%-26s rooms %2d pages 0..%2d  maps to S3 %s" % (name,n,m,h)); assert h[0] == h[1]
