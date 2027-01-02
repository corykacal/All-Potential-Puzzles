# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys, time, itertools
sys.path.insert(0, sys.argv[1])
import one_key_small as o
S = o.settings(4)
perms = list(itertools.permutations(range(4)))
idx = {x: k for k, x in enumerate(S)}
maps = []
for p in perms:
    for z in S:
        maps.append([idx[tuple(x[p[i]] ^ z[i] for i in range(4))] for x in S])
t = time.time(); seen = bytearray(1 << 16); n = 0; bad = 0; big = 0
for m in range(1, 1 << 16):
    if seen[m]: continue
    bits = [k for k in range(16) if m >> k & 1]
    for q in maps:
        r = 0
        for k in bits: r |= 1 << q[k]
        seen[r] = 1
    rule = {S[k] for k in bits}
    f = o.faults(rule, *o.flat(rule)); n += 1
    big = max(big, len(o.flat(rule)[2]))
    if f:
        bad += 1
        if bad < 4: print(m, f[:3])
print(n, "classes", bad, "bad, most places", big, round(time.time() - t, 1), "s")
