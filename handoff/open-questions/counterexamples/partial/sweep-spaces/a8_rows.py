# row_trades: cliques, five rows, seven rows, two-position bound; incidence_single
import itertools
from scipy.optimize import linprog
import numpy as np
rows7=[('5410420A7',0)]
W=[[5,4,1,0,4,2,10,7],[6,7,4,0,3,2,1,0],[0,6,0,11,2,7,4,1],[15,3,8,14,11,9,0,6],[1,0,8,4,0,6,7,2],[0,8,2,1,4,6,0,9],[0,0,4,2,8,1,5,6]]
cA=[16,16,17,32,17,14,16];cB=[21,13,20,34,14,17,13];cH=[22,18,22,35,17,17,16]
def fam(n,W,c): return {frozenset(s) for k in range(n+1) for s in itertools.combinations(range(n),k) if all(sum(w[i] for i in s)<=b for w,b in zip(W,c))}
A,B,H=fam(8,W,cA),fam(8,W,cB),fam(8,W,cH)
W8=['31322000','23012054','20031513','05122304','10204235','56204310','50462301','01432250']; a8=[6,8,7,8,10,15,12,10]; b8=[8,12,11,9,8,11,11,8]
W8=[[int(x) for x in r] for r in W8]
print('seven rows give the same complexes as the eight rows:',A==fam(8,W8,a8),B==fam(8,W8,b8),H==fam(8,W8,[max(x,y) for x,y in zip(a8,b8)]), 'bottom',(fam(8,W,[min(x,y) for x,y in zip(cA,cB)])==fam(8,W8,[min(x,y) for x,y in zip(a8,b8)])==(A&B)))
def facets(K): return [f for f in K if not any(f<g for g in K)]
def share(dem,n):
    # one row rejecting all demands (K,N): w.(N-F)>=1 for facets F of K
    M=[]
    for K,N in dem:
        N=frozenset(map(int,N)); assert N not in K
        for F in facets(K): M.append([ -(i in N)+(i in F) for i in range(n)])
    r=linprog(np.zeros(n),A_ub=np.array(M),b_ub=-np.ones(len(M)),bounds=[(0,None)]*n,method='highs'); return r.status==0
D=[(A,'023'),(A,'125'),(A,'136'),(A,'056'),(B,'015'),(B,'26'),(B,'47')]
print('seven clique: pairs that could share a row',[(i,j) for i,j in itertools.combinations(range(7),2) if share([D[i],D[j]],8)])
nm={id(A):'A',id(B):'B',id(H):'H'}
def two(d,e):
    (K,N),(L,M)=d,e; N=frozenset(map(int,N));M=frozenset(map(int,M))
    for K,N,L,M in((K,N,L,M),(L,M,K,N)):
        if N in L and M in H and L is not K and L is not H: return True
    return False
E8=[(A,'012'),(A,'134'),(A,'046'),(A,'57'),(B,'014'),(B,'136'),(B,'257'),(H,'035')]
print('eight clique: pairs allowed to share',[(i,j) for i,j in itertools.combinations(range(8),2) if share([E8[i],E8[j]],8) and not two(E8[i],E8[j])])
fa='032 014 035 054 134 153 234 245 125 016 126 072 276 017 187 128 082 063 364 467 478 048'.split()
K5=set()
for f in fa:
    for k in range(4): K5|={frozenset(c) for c in itertools.combinations(map(int,f),k)}
R=['603150420','352400102','321009746','054061132','002613244']
print('five rows cut out the order five complex:',fam(9,[[int(x) for x in r] for r in R],[11,9,12,11,9])==K5,'f',[sum(len(s)==k for s in K5) for k in(1,2,3)])
D5=[(K5,x) for x in('012','034','236','146','57')]
print('five clique: pairs that could share',[(i,j) for i,j in itertools.combinations(range(5),2) if share([D5[i],D5[j]],9)])
# homology orders of A,B,H
import sympy
from sympy.matrices.normalforms import smith_normal_form as snf
def tors(K):
    E=sorted(tuple(sorted(s)) for s in K if len(s)==2);T=sorted(tuple(sorted(s)) for s in K if len(s)==3);ix={e:i for i,e in enumerate(E)}
    M=sympy.zeros(len(E),len(T))
    for j,(a,b,c) in enumerate(T): M[ix[a,b],j]=1;M[ix[b,c],j]=1;M[ix[a,c],j]=-1
    S=snf(M,domain=sympy.ZZ); return sorted({abs(S[i,i]) for i in range(min(S.shape))}),len(E),len(T)
for n,K in(('A',A),('B',B),('H',H),('five',K5)): print(n,tors(K))
