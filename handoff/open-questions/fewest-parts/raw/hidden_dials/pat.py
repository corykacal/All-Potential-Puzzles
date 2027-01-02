"""k=7,m=4 in normal form. Pattern per part: a word of place types. digits = fixed demand, '.'=free (no demand), 'x'=never used,
   '?abc' handled as set of options. on places do not collide if NOCOL."""
import sys
from fast import solve
def run(k,pats,circ,nocol=False,limit=1000,pairs=(),full=()):
    """pats: list of lists; entry: frozenset fixed demand, or ('any',set) demand inside set"""
    def extra(S,dem,col,free,poses,I):
        for b,p in enumerate(pats):
            for q,e in enumerate(p):
                if isinstance(e,tuple):
                    for i in range(k):
                        if i not in e[1]:S.add_clause([-dem[b,q,i]])
                else:
                    for i in range(k):S.add_clause([dem[b,q,i] if i in e else -dem[b,q,i]])
                    if nocol and e:
                        for c,v in col.items():
                            if c[:2]==(b,q) or c[2:]==(b,q):S.add_clause([-v])
    return solve(k,[len(p) for p in pats],circ,full=full,limit=limit,extra=extra)
def P(s):
    """'0 01 1 . . ?67' """
    r=[]
    for t in s.split():
        if t=='.':r.append(frozenset())
        elif t[0]=='?':r.append(('any',set(map(int,t[1:]))))
        else:r.append(frozenset(map(int,t)))
    return r
if __name__=='__main__':
    k=int(sys.argv[1]);flags=sys.argv[2];nocol=sys.argv[3]=='n';lim=float(sys.argv[4]);pats=[P(s) for s in sys.argv[5:]]
    r=run(k,pats,[c=='o' for c in flags],nocol,lim)
    if r and r!='timeout':
        for d in r[0]:print(d)
        print(r[1])
