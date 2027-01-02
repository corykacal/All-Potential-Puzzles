from circ import *
import sys
D=int(sys.argv[1]); maxn=int(sys.argv[2]); J=[1,2,3]
S={j:tuple([1]*j) for j in J}
V=vecs(2,D,maxn)
print(len(V))
def cost(v): return max(0,sum(l1(p) for p in v)-2)
def untrim(p): return p
best=[]
for b2 in V:
    c2=cost(b2)
    for b3 in V:
        c3=cost(b3)
        # b1 = -(S2 b2 + S3 b3) with polys not trimmed at low end; use raw
        b1=tuple(padd(pmul(S[2],b2[k]),pmul(S[3],b3[k])) for k in range(2))
        c1=max(0,sum(l1(p) for p in b1)-2)
        c=c1+c2+c3
        if c==0 or c>8: continue
        det=padd(pmul(b2[0],b3[1]),pneg(pmul(b2[1],b3[0])))
        L=oddrate_num(det)
        if L<=1e-6: continue
        M=L
        rate=L/c
        best.append((rate,c,M,b2,b3,b1))
best.sort(reverse=True)
seen=set();out=[]
for x in best:
    if (round(x[0],6),x[1]) in seen: continue
    seen.add((round(x[0],6),x[1])); out.append(x)
best=out
for x in best[:15]: print(x)
