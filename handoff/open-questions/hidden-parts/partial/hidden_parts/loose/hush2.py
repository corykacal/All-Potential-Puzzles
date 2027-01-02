import itertools,time
src=open('hush.py').read().split("def run(")[0]; exec(src)
def run(sizes,gs):
    n=sum(sizes);N=n+sum(gs);C=[];i=0
    for z in list(sizes)+list(gs): C.append(list(range(i,i+z)));i+=z
    k=len(sizes); cl={s:i for i,c in enumerate(C) for s in c}
    def act(f):
        out=[]
        for c in C:
            im={cl[f[s]] for s in c if f[s] is not None}
            if len(im)>1:return None
            out.append((im.pop() if im else None, all(f[s] is not None for s in c)))
        return tuple(out)
    A=set()
    for f in pinj(N):
        a=act(f)
        if a is None: continue
        b=act(inv(f))
        if b is None: continue
        # only nongoal part matters
        A.add(frozenset((a[:k],b[:k])))
    def empties(acts):
        full=frozenset(range(k));S={full};st=[full]
        while st:
            B=st.pop()
            if not B:return True
            for a in acts:
                T=set()
                for i in B:
                    j,s=a[i]
                    if not s:T.add(i)
                    if j is not None and j<k:T.add(j)
                T=frozenset(T)
                if T not in S:S.add(T);st.append(T)
        return False
    def routed(acts):
        ok=set(range(k,len(C)));ch=True
        while ch:
            ch=False
            for i in range(k):
                if i not in ok and any(a[i][1] and a[i][0] in ok for a in acts):ok.add(i);ch=True
        return len(ok)==len(C)
    A=[tuple(x) for x in A if not empties(x)]
    lev=[((i,),A[i]) for i in range(len(A))]; r=1
    while True:
        for idx,acts in lev:
            if routed(acts): print("FAIL",sizes,gs,"pushes",r,acts,flush=True);return
        if r==k: break
        new=[]
        for idx,acts in lev:
            for j in range(idx[-1]+1,len(A)):
                x=acts+A[j]
                if not empties(x): new.append((idx+(j,),x))
        lev=new;r+=1
    print("none",sizes,gs,"acts",len(A),flush=True)
def compositions(n):
    def p(n,m):
        if n==0: yield ()
        for i in range(min(n,m),0,-1):
            for r in p(n-i,i): yield (i,)+r
    return p(n,n)
for N in range(2,7):
    for G in range(1,N):
        for s in compositions(N-G):
            if max(s)==1: continue
            for g in compositions(G): 
                t=time.time();run(s,g)
