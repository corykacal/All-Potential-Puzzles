# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# abstract game: registers A, B, button, latch. false = in, true = out
import itertools, random, sys
def par(w): return sum(w) % 2
def check(m, moves, law=True):
    r = m + 1
    words = list(itertools.product((0,1), repeat=r))
    name = lambda w: None if par(w) else w[1:]
    P = list(itertools.product((0,1), repeat=m))
    def R(s):
        A, B, bt, lt = s[:r], s[r:2*r], s[2*r], s[2*r+1]
        a, b = name(A), name(B)
        if lt and not bt: return a is not None
        if lt and bt: return a is not None and b is not None and (a == b or (a, b) in moves)
        if not lt and bt: return b is not None
        return A == B and a is not None
    def read(s):
        return name(s[:r]) if s[2*r+1] else name(s[r:2*r])
    S = [s for s in itertools.product((0,1), repeat=2*r+2) if R(s)]
    def nb(s):
        for i in range(2*r+2):
            t = s[:i] + (1 - s[i],) + s[i+1:]
            if R(t):
                if law and i == 2*r+1 and t[i] == 1 and s[2*r] == 1: continue
                yield t
    G = {s: list(nb(s)) for s in S}
    for s in S: assert read(s) is not None
    # still classes
    def reach(s):
        seen = {s}; q = [s]
        for u in q:
            for t in G[u]:
                if read(t) == read(s) and t not in seen: seen.add(t); q.append(t)
        return seen
    Rr = {s: reach(s) for s in S}
    calm = {w: tuple(w) + tuple(w) + (1, 0) for w in words if par(w) == 0}
    for s in S:
        c = [calm[w] for w in calm if name(w) == read(s)]
        assert c
        for k in c:
            if k not in Rr[s] or s not in Rr[k]: return False, ("class", s, k)
    turns = {(read(s), read(t)) for s in S for t in G[s] if read(s) != read(t)}
    want = set(moves) if law else set(moves) | {(q, p) for p, q in moves}
    return turns == want, (turns ^ want)
for m in (0, 1, 2):
    P = list(itertools.product((0,1), repeat=m))
    pairs = [(p, q) for p in P for q in P if p != q]
    allm = [set(c) for k in range(len(pairs)+1) for c in itertools.combinations(pairs, k)] if m < 2 else [set(x for x in pairs if random.random() < random.choice((.1,.3,.5,.9))) for _ in range(120)]
    for law in (True, False):
        bad = [x for x in allm for ok, why in [check(m, x, law)] if not ok]
        print("m", m, "law", law, "digraphs", len(allm), "bad", len(bad), bad[:1])
