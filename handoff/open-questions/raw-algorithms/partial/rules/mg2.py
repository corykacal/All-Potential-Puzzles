import random, itertools, pickle
from rule_kinds import *
from mg import is_median_graph_set
random.seed(1)
P4 = rel(3,[(0,0,0),(1,0,0),(1,1,0),(1,1,1),(0,1,1)])
V=5
gens = set()
for r in language([P4, OR, NAND, IMP]):
    if r[0] <= V: gens |= placements(r, V)
gens = sorted(gens)
print(len(gens))
found = 0
for trial in range(20000):
    k = random.randint(2, 7)
    M = (1<<(1<<V))-1
    for g in random.sample(gens, k): M &= g
    pts = [p for p in range(1<<V) if M>>p&1]
    if len(pts) < 3: continue
    if not is_median_graph_set(V, pts):
        found += 1
        if found <= 3: print('non-MG conjunction', k, pts)
print('found', found)
