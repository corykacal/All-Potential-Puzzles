"""Counterexample to the third row of the table in research/universal/topological_computation.md,
"Sharp worst-case size": loopless graph with opposite arrows, B=ceil((H-1)/q)=1, M=B+1=2.

Exhausts every sheet assignment and every adaptive inspection schedule. The referee sees
the lifted station at an inspection, counts pulses, and has q inspections including the
final one. Exact means no correct and faulty play ever give the same evidence."""
from functools import lru_cache
from itertools import permutations, product

def exact(edges, perms, M, H, q):
    """edges: (u,v); goal is -1. True if some adaptive schedule is exact."""
    nbr = {}
    for (u, v), p in zip(edges, perms):
        for i in range(M):
            nbr.setdefault((u, i), []).append(((v, p[i]), 0))      # along the arrow
            if v != -1:
                nbr.setdefault((v, p[i]), []).append(((u, i), 1))  # against the arrow
    @lru_cache(None)
    def win(x, t, left):
        # x known correct at time t, `left` inspections remain including the final one
        cur = {(x, 0)}
        for s in range(t + 1, H + 1):
            new = {(y, d | e) for (z, d) in cur for (y, e) in nbr[z]}
            ends = {c for c in new if c[0][0] == -1}
            if any((y, 1) in ends and (y, 0) in ends for y, _ in ends):
                return False                     # a goal stop is ambiguous
            cur = new - ends
            if s == H:
                return True
            if left > 1:                         # option: inspect at time s
                good = {y for y, d in cur if d == 0}
                if (all((y, 1) not in cur for y in good)
                        and all(win(y, s, left - 1) for y in good)):
                    return True
        return True
    return win((0, 0), 0, q)

def best(n, M, H, q):
    """Exact assignments on the complete bidirected n-vertex graph plus exits. Relabeling the
    sheets at each nonterminal makes every exit map the identity, so only inner arrows vary.
    (The start copy can then be 0 or 1; on two sheets a global swap makes it 0.)"""
    inner = [(u, v) for u in range(n) for v in range(n) if u != v]
    edges = inner + [(u, -1) for u in range(n)]
    S = list(permutations(range(M)))
    ident = (tuple(range(M)),) * n
    return sum(exact(edges, ps + ident, M, H, q) for ps in product(S, repeat=len(inner))), len(S) ** len(inner)

def control(n, M, H, q):
    edges = [(u, v) for u in range(n) for v in range(n) if u != v] + [(u, -1) for u in range(n)]
    plus = tuple((i + 1) % M for i in range(M))
    return exact(edges, [plus] * len(edges), M, H, q)

if __name__ == "__main__":
    for n, H, q in [(3, 2, 1), (3, 3, 2), (3, 3, 3), (3, 4, 3), (3, 4, 4), (4, 3, 2), (4, 3, 3)]:
        good, total = best(n, 2, H, q)
        print(f"K{n} + goal, H={H}, q={q}, B={-(-(H-1)//q)}: {good} of {total} two-sheet "
              f"assignments exact (up to relabeling); add-one on three sheets exact: {control(n, 3, H, q)}")
