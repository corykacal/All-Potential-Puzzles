import sys,random,warnings; warnings.filterwarnings("ignore")
from t1 import solve
import networkx as nx
def mini(n,arcs,rng):
    S=list(arcs); rng.shuffle(S); k=0
    while k<len(S):
        T=S[:k]+S[k+1:]
        if solve(n,T) is None: S=T
        else: k+=1
    vs=sorted({v for e in S for v in e}); ix={v:i for i,v in enumerate(vs)}
    return len(vs),sorted((ix[i],ix[j]) for i,j in S)
class Lib:
    def __init__(s): s.L=[]
    def add(s,n,A):
        G=nx.DiGraph(A)
        for m,B,H in s.L:
            if m==n and len(A)==len(B) and nx.is_isomorphic(G,H): return False
        s.L.append((n,A,G)); return True
def rows(n,A): return [[j for i,j in A if i==v] for v in range(n)]
if __name__=="__main__":
    rng=random.Random(3); L=Lib()
    gs=[(7,[(0, 1), (0, 4), (0, 6), (1, 0), (1, 4), (1, 5), (2, 3), (2, 5), (2, 6), (3, 0), (3, 1), (3, 4), (4, 0), (4, 1), (4, 2), (5, 2), (5, 3), (5, 6), (6, 2), (6, 3), (6, 5)])]
    gs+=[(5,[(i,(i+d)%5) for i in range(5) for d in (1,2,3)])]
    p=[1,2,0,4,3]; gs+=[(5,[(i,j) for i in range(5) for j in range(5) if i!=j and p[i]!=j])]
    gs+=[(4,[(i,j) for i in range(4) for j in range(4) if i!=j])]
    for l in open('c9.txt'):
        if l[0]=='[':
            r=eval(l); gs.append((9,[(i,j) for i in range(9) for j in r[i]]))
    for n,a in gs:
        for t in range(25):
            m,A=mini(n,a,rng)
            if L.add(m,A): print(n,'->',m,len(A),rows(m,A),flush=True)
