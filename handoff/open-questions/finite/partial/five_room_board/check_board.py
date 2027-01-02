"""Check the stored 5 by 5 contact board from its printed table.

    python -B check_board.py b55contact.txt

A pose is (column, row, level). It is legal when the cell is open and the level is allowed for
its column and its row. Every legal pose carries one of five labels. The program rebuilds the
legal poses from the marks, and checks that there are no legal squares, that every label is a
tree, and that any two labels touch in exactly one step.
"""
import itertools, sys
L = [l for l in open(sys.argv[1]).read().splitlines() if l.strip()]
i = next(k for k, l in enumerate(L) if l.startswith("cols"))
A = [set(map(int, a)) for a in L[i].split()[1:]]
lab, legal = {}, set()
rows = L[i+1:]
for r, line in enumerate(rows):
    y = len(rows)-1-r
    w = line.split()
    cells, B, rest = w[0], set(map(int, w[1])), w[2:]
    for z in range(3):
        for x in range(len(A)):
            v = rest[z*len(A)+x]
            ok = cells[x] == "." and z in A[x] and z in B
            assert ok == (v != "-"), (x, y, z)
            if ok:
                legal.add((x, y, z)); lab[x, y, z] = int(v)
step = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
add = lambda p, d: tuple(a+b for a, b in zip(p, d))
edges = [(p, add(p, d)) for p in legal for d in step if add(p, d) in legal]
squares = sum({add(p, a), add(p, b), add(add(p, a), b)} <= legal for p in legal for a, b in itertools.combinations(step, 2))
inside = {k: 0 for k in range(5)}; cross = {}
comp = {p: p for p in legal}
def find(p):
    while comp[p] != p: p = comp[p]
    return p
for p, q in edges:
    if lab[p] == lab[q]: inside[lab[p]] += 1; comp[find(p)] = find(q)
    else: k = tuple(sorted((lab[p], lab[q]))); cross[k] = cross.get(k, 0)+1
size = {k: sum(v == k for v in lab.values()) for k in range(5)}
trees = all(inside[k] == size[k]-1 and len({find(p) for p in legal if lab[p] == k}) == 1 for k in range(5))
print("poses", len(legal), "steps", len(edges), "squares", squares, "trees", trees, "contacts", sorted(cross.values()), "pairs", len(cross))
