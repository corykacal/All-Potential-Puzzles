"""Transfer over x. thin=True: no face has an open two by two block. Largest total number of loops, pure Python, b,c<=4."""
import sys,time
from functools import lru_cache
from dp import nbrs,holefree,canon,make_step
def thinset(s): return not any({(y+1,z),(y,z+1),(y+1,z+1)}<=s for y,z in s)
def faces(b,c,thin):
    al=[(y,z) for y in range(b) for z in range(c)]
    for m in range(1,1<<(b*c)):
        s=frozenset(al[i] for i in range(b*c) if m>>i&1)
        if (not thin or thinset(s)) and canon(s,b,c) and holefree(s,b,c): yield s
def best(b,c,Xmax,thin,target=None):
    N=nbrs(b,c);sb,sc=make_step(b),make_step(c);res=[0]*(Xmax+1);wit={}
    nD=0;mx=0
    for D in faces(b,c,thin):
        nD+=1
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
        pairs=[(A,B) for A in range(1,1<<b) for B in range(1,1<<c) if comps(A,B)]
        if thin:
            tr={}
            for A,B in pairs:
                tr[A,B]=[(A2,B2) for A2,B2 in pairs if not((A&A2)&((A&A2)>>1)) and not((B&B2)&((B&B2)>>1)) and comps(A&A2,B&B2)]
        else: tr={p:[q for q in pairs if comps(p[0]&q[0],p[1]&q[1])] for p in pairs}
        cur={(A,B,0,0,tuple(range(len(comps(A,B))))):0 for A,B in pairs}
        for x in range(1,Xmax):
            nxt={}
            for (A,B,u,v,pi),val in cur.items():
                for A2,B2 in tr[A,B]:
                    u1=sb(A,u,A2,True);v1=sc(B,v,B2,True);u2=sb(A,u,A2,False);v2=sc(B,v,B2,False)
                    fin=u1 is not None and v1 is not None; go=u2 is not None and v2 is not None and x<Xmax-1
                    if not(fin or go): continue
                    lk=links(A,B,A2,B2);n=len(comps(A2,B2));m=max(pi)+1;par=list(range(m+n));val2=val
                    for i,j in lk:
                        a,bb=pi[i],m+j
                        while par[a]!=a:a=par[a]
                        while par[bb]!=bb:bb=par[bb]
                        if a==bb:val2+=1
                        else:par[a]=bb
                    if fin and val2>res[x+1]: res[x+1]=val2;wit[x+1]=sorted(D)
                    if go:
                        lab={};t=[]
                        for j in range(n):
                            a=m+j
                            while par[a]!=a:a=par[a]
                            t.append(lab.setdefault(a,len(lab)))
                        key=(A2,B2,u2,v2,tuple(t))
                        if nxt.get(key,-1)<val2:nxt[key]=val2
            cur=nxt;mx=max(mx,len(cur))
    return res[2:],wit,nD,mx
if __name__=='__main__':
    b,c,X=map(int,sys.argv[1:4]);thin=len(sys.argv)>4 and sys.argv[4]=='thin';t=time.time()
    r,w,nD,mx=best(b,c,X,thin)
    print('cross-section',b,c,'thin' if thin else 'any','loops for X=2..:',r,'canonical yz faces',nD,'states',mx,round(time.time()-t,1),'s')
    for k in w:print(k,w[k])
