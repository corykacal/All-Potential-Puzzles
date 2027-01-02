import random, statistics as st, sys
from collections import Counter, deque

def attempt(P, choose, rng, budget, patience=30, h0=0.002, h1=0.05):
    s = P.start; last = []; seen = {s}; visits = Counter({s: 1})
    best = P.progress(s) if P.progress else None
    stale = n = undo = 0; quit_at = None; why = None; prev = None; steps = []
    while True:
        if P.goal(s): why = "solved"; break
        opts = P.moves(s)
        if not opts: why = "dead end"; break
        if n >= budget: why = "budget"; break
        if quit_at is None and rng.random() < h0 + (h1 if stale >= patience else 0): quit_at = n; quit_state = s
        m, t = choose(P, s, opts, last, rng)
        undo += (t == prev)
        last.append(s); prev = s; s = t; n += 1; steps.append(s)
        visits[s] += 1
        gain = s not in seen or (best is not None and P.progress(s) > best)
        seen.add(s)
        if best is not None: best = max(best, P.progress(s))
        stale = 0 if gain else stale + 1
    return dict(end=why, moves=n, quit_at=quit_at, undo=undo, distinct=len(seen), visits=visits, last=s)

def pick(rng, xs): return xs[rng.randrange(len(xs))]

def wanderer(K=3, notice=0.9, lapse=0.05):
    def choose(P, s, opts, last, rng):
        if rng.random() < lapse: return pick(rng, opts)
        recent = last[-K:] if K else []
        fresh = [o for o in opts if o[1] not in recent or rng.random() > notice]
        return pick(rng, fresh or opts)
    return choose

def improver(K=3, notice=0.9, lapse=0.05):
    def choose(P, s, opts, last, rng):
        if rng.random() < lapse: return pick(rng, opts)
        recent = last[-K:] if K else []
        fresh = [o for o in opts if o[1] not in recent or rng.random() > notice] or opts
        here = P.progress(s)
        vals = [P.progress(o[1]) for o in fresh]
        top = max(vals)
        return pick(rng, [o for o, v in zip(fresh, vals) if v == top])
    return choose

def planner(K=3, notice=0.9, lapse=0.05, stop=0.1, miss=0.2, depth=5, noise=1.0, prune=None, scale=1.0):
    BIG = 1e9
    def choose(P, s, opts, last, rng):
        if rng.random() < lapse: return pick(rng, opts)
        recent = last[-K:] if K else []
        fresh = [o for o in opts if o[1] not in recent or rng.random() > notice] or opts
        prog = P.progress or (lambda x: 0)
        def value(x): return BIG if P.goal(x) else prog(x)/scale + rng.gauss(0, noise)
        # leaf: [value, depth, state, first option]
        leaves = []; known = {s} | set(recent)
        for o in fresh:
            leaves.append([value(o[1]), 1, o[1], o]); known.add(o[1])
        while True:
            open_ = [l for l in leaves if l[1] < depth and l[0] < BIG]
            if not open_ or max(l[0] for l in leaves) >= BIG: break
            if rng.random() < stop: break
            l = max(open_, key=lambda l: l[0])
            kids = []
            for o in P.moves(l[2]):
                if o[1] in known or rng.random() < miss: continue
                known.add(o[1]); kids.append([value(o[1]), l[1]+1, o[1], l[3]])
            leaves.remove(l)
            if kids: leaves += kids
            else: l[1] = depth; leaves.append(l)
        top = max(l[0] for l in leaves)
        return pick(rng, [l for l in leaves if l[0] == top])[3]
    return choose

class Puz: pass
def hanoi(n):
    P = Puz(); P.name = f"Hanoi {n}"; P.start = (0,)*n
    def moves(s):
        r = []
        for a in range(3):
            for b in range(3):
                if a == b: continue
                A = [i for i in range(n) if s[i] == a]; B = [i for i in range(n) if s[i] == b]
                if A and (not B or min(A) < min(B)):
                    t = list(s); t[min(A)] = b; r.append(((a, b), tuple(t)))
        return r
    P.moves = moves; P.goal = lambda s: all(x == 2 for x in s); P.progress = lambda s: sum(x == 2 for x in s); return P
def jugs(caps, start, goal):
    P = Puz(); P.name = f"Jugs {caps}"; P.start = start
    def moves(s):
        r = []
        for a in range(3):
            for b in range(3):
                if a != b and s[a] and s[b] < caps[b]:
                    q = min(s[a], caps[b]-s[b]); t = list(s); t[a] -= q; t[b] += q; r.append(((a, b), tuple(t)))
        return r
    P.moves = moves; P.goal = lambda s: s == goal; P.progress = lambda s: -sum(abs(x-y) for x, y in zip(s, goal)); return P
def rush(rows, name):
    # rows of 6 chars, 'A' the target, moves = slide any length
    cars = {}
    for y, r in enumerate(rows):
        for x, c in enumerate(r):
            if c not in '.o': cars.setdefault(c, []).append((x, y))
    ks = sorted(cars); info = []
    for k in ks:
        cs = cars[k]; hor = cs[0][1] == cs[1][1]; info.append((hor, cs[0][1] if hor else cs[0][0], len(cs)))
    P = Puz(); P.name = name
    P.start = tuple((cars[k][0][0] if i[0] else cars[k][0][1]) for k, i in zip(ks, info))
    def occ(s):
        g = {}
        for j, ((h, l, n), p) in enumerate(zip(info, s)):
            for q in range(n): g[(p+q, l) if h else (l, p+q)] = j
        return g
    def moves(s):
        g = occ(s); r = []
        for j, ((h, l, n), p) in enumerate(zip(info, s)):
            for d in (-1, 1):
                q = p
                while True:
                    c = q-1 if d < 0 else q+n
                    if not 0 <= c < 6 or ((c, l) if h else (l, c)) in g: break
                    q += d; t = list(s); t[j] = q; r.append(((ks[j], q-p), tuple(t)))
        return r
    P.moves = moves; P.goal = lambda s: s[0] == 4
    def prog(s):
        g = occ(s); return -sum((x, info[0][1]) in g for x in range(s[0]+2, 6))
    P.progress = prog; return P
def bfs(P):
    d = {P.start: 0}; q = deque([P.start]); best = None
    while q:
        s = q.popleft()
        if P.goal(s) and best is None: best = d[s]
        for _, t in P.moves(s):
            if t not in d: d[t] = d[s]+1; q.append(t)
    return best, len(d)
PUZ = [jugs((8,5,3),(8,0,0),(4,4,0)), hanoi(3), hanoi(4),
  rush(["BB...C","D..E.C","DAAE.C","D..E..","F...GG","F.HHH."], "Rush Hour easy"),
]
def report(P, name, ch, runs=500, seed=1, mult=20):
    opt, size = bfs(P); budget = max(100, mult*opt)
    R = [attempt(P, ch, random.Random(seed*100003+i), budget) for i in range(runs)]
    mv = sorted(r['moves'] if r['end'] == 'solved' else 10**9 for r in R); med = mv[runs//2]
    sol = sum(r['end'] == 'solved' for r in R)/runs
    pas = sum(r['end'] == 'solved' and r['quit_at'] is None for r in R)/runs
    und = sum(r['undo'] for r in R)/max(1, sum(r['moves'] for r in R))
    print(f"{P.name:22s} opt {opt:3d} states {size:5d} {name:16s} solved {sol:.2f} med {med if med<10**9 else '>'+str(budget)} beforequit {pas:.2f} undo {und:.2f}")
if __name__ == '__main__':
    for P in PUZ:
        for n, c in [("random", wanderer(0,0,1)), ("wanderer", wanderer()), ("improver", improver()), ("planner", planner())]:
            report(P, n, c)
