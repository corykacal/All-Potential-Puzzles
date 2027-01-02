import sys
from itertools import product
from fast import solve
def run(k,sizes,circ,n1,limit=300,extra_full=(),verbose=True,also=()):
    """part 0 is a dial 0,1,F^n1 ; no free place of another part blocks all of F. also: other parts with the same property"""
    sizes=[n1+2]+list(sizes)
    def extra(S,dem,col,free,poses,I):
        for b in (0,)+tuple(also):
            i,j=(0,1) if b==0 else (2*b,2*b+1)
            for q in range(sizes[b]):
                for s in range(k):
                    S.add_clause([dem[b,q,s] if (q,s) in((0,i),(1,j)) else -dem[b,q,s]])
            for t in range(len(sizes)):
                if t==b:continue
                for q in range(sizes[t]):
                    S.add_clause([-free[t,q]]+[-(col[b,x,t,q] if b<t else col[t,q,b,x]) for x in range(2,sizes[b])])
    return solve(k,sizes,circ,limit=limit,extra=extra,full=[(0,(0,1))]+[(b,(2*b,2*b+1)) for b in also],verbose=verbose)
def show(r):
    if r and r!='timeout':
        for d in r[0]:print('  ',d)
        print('  ',r[1])
if __name__=='__main__':
    k=int(sys.argv[1]);n=int(sys.argv[2]);sizes=list(map(int,sys.argv[3].split(',')))
    show(run(k,sizes,[True]*(len(sizes)+1),n,float(sys.argv[4]) if len(sys.argv)>4 else 300,also=eval(sys.argv[5]) if len(sys.argv)>5 else ()))
