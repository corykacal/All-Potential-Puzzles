"""Exact check of interlocking cubes without a frame.

A filled cube of side N is cut into parts 1..n. Parts slide by whole cubes, in any groups.
The last part is held still, which is no loss because moving a group is the same as moving
the others the other way. After each step every part that is wholly outside the cube is gone.

play(solids, N) searches ALL states that can be reached, with all groups of parts.
forced(...) says whether the reachable states form the single line in which the parts
leave in the order 1, 2, ..., n-1 and the parts behind part i never move before i is gone.

Run: python3 interlock_check.py
"""
from collections import deque
from itertools import product

DIRS = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]

def edge_owner(n, N, c):
    """The chain along one edge. c = (depth from the side, place along the edge, depth from the top)."""
    u, y, w = c
    a, b = (w, u) if y % 2 == 0 else (u, w)
    if y == 0: k = n
    elif a == 0 and b <= 1: k = max(y - 1, 1)
    elif a == 3 and b <= 1: k = y - 1 if y > 1 else n
    elif (a == 0 and b <= 3) or (a == 1 and b <= 2): k = y
    else: k = n
    return min(k, n)

def edge_chain(n, N):
    s = {p: set() for p in range(1, n + 1)}
    for c in product(range(N), repeat=3): s[edge_owner(n, N, c)].add(c)
    return s

def connected(cells):
    cells = set(cells)
    if not cells: return False
    st = [next(iter(cells))]; seen = set(st)
    while st:
        c = st.pop()
        for d in DIRS:
            e = (c[0]+d[0], c[1]+d[1], c[2]+d[2])
            if e in cells and e not in seen: seen.add(e); st.append(e)
    return len(seen) == len(cells)

def play(solids, N, limit=200000):
    """Map from each reachable state to its neighbours. A state is a tuple of places, None = gone."""
    names = sorted(solids); n = len(names); cells = [sorted(solids[p]) for p in names]
    sets = [set(c) for c in cells]
    memo = {}
    def hit(i, j, d):
        k = (i, j, d)
        if k not in memo:
            memo[k] = any((x+d[0], y+d[1], z+d[2]) in sets[j] for x, y, z in cells[i])
        return memo[k]
    def out(i, d):
        return all(not (0 <= x+d[0] < N and 0 <= y+d[1] < N and 0 <= z+d[2] < N) for x, y, z in cells[i])
    home = ((0,0,0),) * n
    graph = {}; todo = deque([home]); seen = {home}
    while todo:
        s = todo.popleft(); nxt = []
        here = [i for i in range(n - 1) if s[i] is not None]
        for mask in range(1, 1 << len(here)):
            G = {here[k] for k in range(len(here)) if mask >> k & 1}
            still = [i for i in here if i not in G] + [n - 1]
            for d in DIRS:
                q = {i: (s[i][0]+d[0], s[i][1]+d[1], s[i][2]+d[2]) for i in G}
                if any(hit(i, j, tuple(q[i][k]-s[j][k] for k in range(3))) for i in G for j in still): continue
                t = list(s)
                for i in G: t[i] = q[i]
                for i in range(n - 1):
                    if t[i] is not None and out(i, t[i]): t[i] = None
                t = tuple(t); nxt.append(t)
                if t not in seen:
                    seen.add(t); todo.append(t)
                    if len(seen) > limit: raise MemoryError("too many states")
        graph[s] = nxt
    return graph

def forced(solids, N):
    """Returns (True, number of states) if the whole play is one line in the order 1, 2, ..., n-1."""
    n = len(solids); g = play(solids, N)
    for s in g:
        i = 0
        while i < n - 1 and s[i] is None: i += 1
        if any(s[j] != (0,0,0) for j in range(i + 1, n)): return False, s
        if i < n - 1 and sum(1 for x in s[i] if x) > 1: return False, s
    if ((None,) * (n - 1) + ((0,0,0),)) not in g: return False, "not all parts come off"
    return True, len(g)

if __name__ == "__main__":
    for N in range(4, 9):
        for n in range(2, N):
            s = edge_chain(n, N)
            assert all(connected(c) for c in s.values()), (n, N)
            ok = forced(s, N)
            assert ok == (True, 2 * n - 1), (n, N, ok)
            print(f"cube {N}: {n} parts, sizes {[len(s[p]) for p in sorted(s)]}, one line of {ok[1]} states")
