import sys
sys.path.insert(0, '.')
from cl import closure, counted_least_ok
n = 5
found = []
# enumerate induced paths (snakes) starting at 0, up to 6 vertices
def rec(p, S):
    if len(p) >= 2:
        if closure(p, n, 3) != set(p):
            found.append(list(p)); return True
    if len(p) == 6: return False
    u = p[-1]
    for i in range(n):
        v = u ^ (1 << i)
        if v in S: continue
        # induced: v adjacent only to u among p
        if any(bin(v ^ w).count('1') == 1 for w in p[:-1]): continue
        p.append(v); S.add(v)
        r = rec(p, S)
        p.pop(); S.discard(v)
    return False
rec([0], {0})
print("snakes on 5 switches with <=6 settings that are not 3-rule sets:", len(found))
print(found[:5])
