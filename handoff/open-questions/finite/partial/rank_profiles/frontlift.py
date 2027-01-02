import sys,subprocess,numpy as np
from math import comb,prod
from front import lp
def trim(n,ps,x):
    """turn a covering solution into exact rank counts by deleting surplus ranks"""
    from collections import Counter
    c=Counter({p:int(round(v)) for p,v in zip(ps,x) if round(v)>0})
    for r in range(1,n+1):
        s=sum(k for p,k in c.items() if r in p)-comb(n,r)
        while s>0:
            p=max((p for p in c if r in p and c[p]>0),key=lambda p:(len(p),c[p])); t=min(s,c[p]); c[p]-=t; c[tuple(q for q in p if q!=r)]+=t; s-=t
            c=Counter({p:k for p,k in c.items() if k})
    return c
def audit(n,k,Q,f):
    own=np.fromfile(f,np.uint32); W=comb(n,n//2); S=np.arange(1,2**n,dtype=np.uint32); own=own[1:]
    assert own.max()==W-1 and len(np.unique(own))==W
    pc=np.array([bin(i).count('1') for i in range(1<<11)]); pop=pc[S&2047]+pc[S>>11]
    o=np.lexsort((pop,own)); S=S[o];own=own[o];pop=pop[o]
    same=own[1:]==own[:-1]; assert np.all((S[1:][same]&S[:-1][same])==S[:-1][same]) and np.all(pop[1:][same]>pop[:-1][same])
    step=pop.copy().astype(np.int64); step[1:][same]-=pop[:-1][same]
    start=np.flatnonzero(np.r_[True,~same]); L=np.diff(np.r_[start,len(S)]); P=np.multiply.reduceat(step+1,start)
    return L.max()+1,P.max()-1
if __name__=='__main__':
    n,k,Q=map(int,sys.argv[1:4]); ok=False
    for seed in range(int(sys.argv[4]) if len(sys.argv)>4 else 10):
        R,ps=lp(n,k-1,Q+1,True,seed)
        if R.x is None: print('no integer solution',R.message); break
        c=trim(n,ps,R.x); assert sum(c.values())==comb(n,n//2)
        inp=''.join(f"{sum(1<<(r-1) for r in p)} {v}\n" for p,v in c.items())
        r=subprocess.run(['./lift3',str(n),str(seed),f'w_{n}_{k}.bin',sys.argv[5] if len(sys.argv)>5 else '60'],input=inp,text=True,capture_output=True)
        print(n,k,Q,'seed',seed,'types',len(c),r.returncode,r.stderr.strip(),flush=True)
        if r.returncode==0:
            print('audit',audit(n,k,Q,f'w_{n}_{k}.bin'),' '.join(''.join('0123456789abcdefghijklmn'[q] for q in p)+':'+str(v) for p,v in sorted(c.items()))); ok=True; break
