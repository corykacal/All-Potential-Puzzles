"""all switches demanded on exactly one bar, only at its host end. optional eff: every position of other bars legal w/o i"""
import sys
from s import *
def deg1(eff):
    def extra(S,D,X,nv,m,k): pass
    return extra
def run1(k,d,s,z,eff=False,**kw):
    def extra(S,D,X,nv,m,k):
        host={}
        for b in range(d): host[b,0]=2*b; host[b,2]=2*b+1
        for b in range(d,d+s): host[b,2]=d+b
        for b in range(m):
            for a in range(3):
                for i in range(k):
                    if host.get((b,a))!=i: S.add_clause([-D[b][a][i]])
        if eff:
            from itertools import combinations
            hb={i:b for (b,a),i in host.items()}; hp={i:a for (b,a),i in host.items()}
            def x(b,a,c,e): return X[b,a,c,e] if b<c else X[c,e,b,a]
            # witness pose per (c,p,i)
            for c in range(m):
                for p in range(3):
                    for i in range(k):
                        if hb[i]==c: continue
                        w=[[nv() for a in range(3)] for b in range(m)]
                        for b in range(m):
                            S.add_clause(w[b])
                            for a,e in combinations(range(3),2): S.add_clause([-w[b][a],-w[b][e]])
                        S.add_clause([w[c][p]]); S.add_clause([-w[hb[i]][hp[i]]])
                        for b,c2 in combinations(range(m),2):
                            for a in range(3):
                                for e in range(3): S.add_clause([-w[b][a],-w[c2][e],-x(b,a,c2,e)])
    return run(k,d,s,z,extra=extra,**kw)
if __name__=="__main__":
    k,m,eff=map(int,sys.argv[1:4])
    for sp in splits(k,m): run1(k,*sp,eff=bool(eff))
