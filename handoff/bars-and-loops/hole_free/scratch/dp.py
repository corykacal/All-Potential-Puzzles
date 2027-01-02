"""Largest total number of independent loops over ALL hole-free triples in X by b by c (b,c<=4), pure Python transfer over x."""
import sys,time,itertools
from functools import lru_cache
def nbrs(b,c):
    N={}
    for y in range(b):
        for z in range(c):
            N[y,z]=[(y+d,z+e) for d,e in((1,0),(-1,0),(0,1),(0,-1)) if 0<=y+d<b and 0<=z+e<c]
    return N
def holefree(cells,b,c):
    wall={(y,z) for y in range(-1,b+1) for z in range(-1,c+1)}-cells
    st=[(-1,-1)];seen={(-1,-1)}
    while st:
        y,z=st.pop()
        for d in(-1,0,1):
            for e in(-1,0,1):
                q=(y+d,z+e)
                if q in wall and q not in seen:seen.add(q);st.append(q)
    return len(seen)==len(wall)
def faces(b,c):
    al=[(y,z) for y in range(b) for z in range(c)]
    for m in range(1,1<<(b*c)):
        s=frozenset(al[i] for i in range(b*c) if m>>i&1)
        if holefree(s,b,c): yield s
def canon(s,b,c):
    im=[]
    for fy in(0,1):
        for fz in(0,1):
            t=[((b-1-y if fy else y),(c-1-z if fz else z)) for y,z in s]
            im.append(sorted(t))
            if b==c: im.append(sorted((z,y) for y,z in t))
    return sorted(s)==min(im)
def adj(a,b): return any(abs(i-j)<=1 for i in a for j in b)
def make_step(w):
    full=range(w)
    @lru_cache(None)
    def step(prev,u,new,last):
        "prev,new: bitmasks of OPEN cells. returns new flag or None when a wall piece is loose"
        pc=[i for i in full if not prev>>i&1]; nc=[i for i in full if not new>>i&1]
        pin=[i for i in pc if 0<i<w-1]; prim=[i for i in pc if i in(0,w-1)]
        nin=[i for i in nc if 0<i<w-1]; nrim=[i for i in nc if i in(0,w-1)]
        if last:
            return None if u and not adj(pin,nc) else 0
        ok=adj(nin,nrim) or adj(nin,prim) or (not u and adj(nin,pin))
        if u:
            if adj(pin,nrim) or (ok and adj(pin,nin)):
                if adj(pin,nin): ok=True
            elif adj(pin,nin): pass
            else: return None
        return int(bool(nin) and not ok)
    return step
def best(b,c,Xmax,only=None,verbose=False):
    N=nbrs(b,c);sb,sc=make_step(b),make_step(c)
    res=[0]*(Xmax+1); wit=[None]*(Xmax+1)
    for D in faces(b,c):
        if not canon(D,b,c): continue
        @lru_cache(None)
        def comps(A,B):
            S={(y,z) for y,z in D if A>>y&1 and B>>z&1};out=[]
            while S:
                s=S.pop();k=[s];st=[s]
                while st:
                    for q in N[st.pop()]:
                        if q in S:S.remove(q);k.append(q);st.append(q)
                out.append(frozenset(k))
            return sorted(out,key=min)
        @lru_cache(None)
        def links(A,B,A2,B2):
            o,n=comps(A,B),comps(A2,B2);r=[]
            for k in comps(A&A2,B&B2):
                p=min(k); r.append((next(i for i,s in enumerate(o) if p in s),next(i for i,s in enumerate(n) if p in s)))
            return r
        pairs=[(A,B) for A in range(1<<b) for B in range(1<<c)]
        cur={}
        for A,B in pairs: cur[A,B,0,0,tuple(range(len(comps(A,B))))]=0
        for x in range(1,Xmax):
            # close with a last row
            nxt={}
            for (A,B,u,v,pi),val in cur.items():
                for A2,B2 in pairs:
                    lk=links(A,B,A2,B2)
                    u1=sb(A,u,A2,True);v1=sc(B,v,B2,True);u2=sb(A,u,A2,False);v2=sc(B,v,B2,False)
                    fin=u1 is not None and v1 is not None; go=u2 is not None and v2 is not None and x<Xmax-1
                    if not(fin or go): continue
                    # union find on old classes + new comps
                    k=len(pi);n=len(comps(A2,B2));m=max(pi,default=-1)+1
                    par=list(range(m+n));val2=val
                    for i,j in lk:
                        a,bb=pi[i],m+j
                        while par[a]!=a:a=par[a]
                        while par[bb]!=bb:bb=par[bb]
                        if a==bb:val2+=1
                        else:par[a]=bb
                    if fin and val2>res[x+1]:
                        res[x+1]=val2; wit[x+1]=(sorted(D),)
                    if go:
                        lab={};t=[]
                        for j in range(n):
                            a=m+j
                            while par[a]!=a:a=par[a]
                            t.append(lab.setdefault(a,len(lab)))
                        key=(A2,B2,u2,v2,tuple(t))
                        if nxt.get(key,-1)<val2:nxt[key]=val2
            cur=nxt
        if verbose: print(sorted(D),res[2:],flush=True)
    return res
if __name__=='__main__':
    b,c,X=map(int,sys.argv[1:4]);t=time.time()
    print('cross-section',b,'x',c,'max loops for X=2..:',best(b,c,X)[2:],round(time.time()-t,1),'s')
