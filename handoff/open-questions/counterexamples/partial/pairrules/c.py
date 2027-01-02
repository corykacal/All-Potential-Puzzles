from pr import *
t2=(2,path(2));r2=[0,1];S3=list(product((0,1),repeat=3));L=[v for v in S3 if any(v)]
blk=[[0],[1],[2,3]]
m=M([t2,t2,t2,(4,ring(4))],{(i,3):{(0,a) for a in blk[i]} for i in range(3)},[r2]*3)
# fill also the four-cycle of the dial
E={};
for p in m.poses:
    for i,q in m.steps(p):
        if p<q:E[p,q]=len(E)
rows=[]
for p in m.poses:
    S=[(i,q) for i,q in m.steps(p) if p<q]
    for (i,q),(j,r) in combinations(S,2):
        if i!=j:
            t=list(p);t[i]=q[i];t[j]=r[j];t=tuple(t)
            if t in m.P: rows.append(sum(1<<E[min(a,b),max(a,b)] for a,b in((p,q),(p,r),(q,t),(r,t))))
r0=rank2(rows)
c=[(1,1,1,a) for a in range(4)];rows.append(sum(1<<E[min(a,b),max(a,b)] for a,b in zip(c,c[1:]+c[:1])))
print('dial of four: b1 open',len(E)-len(m.poses)+1-r0,'b1 with the dial square filled',len(E)-len(m.poses)+1-rank2(rows))
# the rule on seven switches from the note
A,B,C,D='01100','00101','00011','01010'
base=[A,'01101',B,'01110','01111','00111',D,'01011',C,'10101','10100','10000','10010','11010']
X=[A,'01101',B,'10101','10100','10000','10010','11010',D,'01011',C];Y=[A,'01110',D,'11010','10010','10000','10100','10101',B,'00111',C]
R=[b+'00' for b in base]+[b+'10' for b in X]+[b+'01' for b in Y]+[A+'11',C+'11'];R=[tuple(map(int,r)) for r in R]
print(len(R),len(set(R)),'corner',corner(R),'b',rb1(R)[0::2])
for T in combinations(range(7),3):
    s={tuple(v[i] for i in T) for v in R}
    if len(s)==7: print('switches',T,'show seven, missing',set(S3)-s)
# smallest connected cornerfree loopfree rule on four switches, some three show seven
V=list(product((0,1),repeat=4));best=None
for m_ in range(1,1<<16):
    if best and bin(m_).count('1')>=best[0]: continue
    if bin(m_).count('1')<7: continue
    R4=[V[i] for i in range(16) if m_>>i&1]
    T=[T for T in combinations(range(4),3) if len({tuple(v[i] for i in T) for v in R4})==7]
    if T and corner(R4) is None:
        k,_,b=rb1(R4)
        if k==1 and b==[0]: best=(len(R4),R4,T)
print(best)
