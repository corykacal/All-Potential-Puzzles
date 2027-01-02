"""every puzzle with 2 or 3 positions, up to renaming: least number of plates per kind"""
import sys,time
from itertools import permutations
from findm import *
cap=int(sys.argv[1]); lim=float(sys.argv[2])
def classes(N):
    pr=[(u,v) for u in range(N) for v in range(N) if u!=v]; seen=set()
    for m in range(1<<len(pr)):
        E={pr[i] for i in range(len(pr)) if m>>i&1}
        can=min(tuple(sorted((g[u],g[v]) for u,v in E)) for g in permutations(range(N)))
        if can not in seen: seen.add(can); yield N,can
kinds=['free','B','R3','BR2','BR3']
print('puzzle'.ljust(44),*[k.rjust(6) for k in kinds],'| with latch',*[k.rjust(6) for k in kinds])
for N in(2,3):
    for N,E in sorted(classes(N),key=lambda x:len(x[1])):
        Z={p:{v for u,v in E if u==p} for p in range(N)}
        row=[]
        for latch in(False,True):
            for k in kinds:
                undo=all((v,u) in E for u,v in E)
                if not latch and not undo: row.append('-'); continue
                r=least(Z,k,latch,cap,lim)
                row.append('none' if r is None else 't%d'%r[1] if r[0]=='time' else str(r[0]))
        print((str(N)+' '+' '.join('%d>%d'%e for e in E)).ljust(44),*[x.rjust(6) for x in row[:5]],'|           ',*[x.rjust(6) for x in row[5:]],flush=True)
