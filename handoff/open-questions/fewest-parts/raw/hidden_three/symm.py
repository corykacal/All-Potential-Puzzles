"""symmetric search: python3 symm.py k fixed hid(comma) swap images seed maxtime : involution pairs visible bars except `fixed` last; hidden bars flipped (or swapped in pairs if swap=1)"""
import sys
from vis4 import run
def auto(k,fixed,hid,mode):
    z=len(hid); m=k+z
    pv=list(range(m)); fl=[0]*m
    for b in range(0,k-fixed-1,2): pv[b],pv[b+1]=b+1,b
    if mode==1:
        for b in range(k,m-1,2): pv[b],pv[b+1]=b+1,b
    elif mode==0:
        for b in range(k,m): fl[b]=1
    elif mode==2:
        for b in range(k,m-1,2): pv[b],pv[b+1]=b+1,b; fl[b]=fl[b+1]=1
    def pre(S,X,nv):
        pl=[2]*k+hid
        for (b,a,c,e),v in X.items():
            f=lambda b,a:(pv[b],pl[b]-1-a if fl[b] else a)
            w=X[f(b,a)+f(c,e)] if f(b,a)[0]!=f(c,e)[0] else None
            if w and w!=v: S.add_clause([-v,w]);S.add_clause([v,-w])
    return pre
if __name__=="__main__":
    k=int(sys.argv[1]);fixed=int(sys.argv[2]);hid=list(map(int,sys.argv[3].split(',')));mode=int(sys.argv[4]);images=int(sys.argv[5]);seed=int(sys.argv[6]);mt=float(sys.argv[7])
    print(sys.argv[1:],flush=True)
    run(k,len(hid),images=images,seed=seed,hid=hid,pre=auto(k,fixed,hid,mode),sym=0,quiet=1,maxtime=mt)
