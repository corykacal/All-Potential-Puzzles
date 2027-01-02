# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys, time, random
sys.path.insert(0, "lab")
import level_rods as L
t0=time.time()
rng = random.Random(7)
lists = [(3, L.random_rules(rng, 3, k)) for k in (1, 1, 2, 2) for _ in range(4)]
print(sum(L.same_puzzle(n, f) for n, f in lists), len(lists), round(time.time()-t0,2), flush=True)
print(sum(L.solids_match(*L.machine(n, f)) for n, f in lists[:4]), round(time.time()-t0,2), flush=True)
print([round(float(x), 3) for x in L.worst_errors(rng, 60)], round(time.time()-t0,2), flush=True)
print(L.bumps_meet(rng, 60), round(time.time()-t0,2), flush=True)
