"""Least number of cubes of three polycubes with no first step, each pair separable, inside a box."""
import sys, itertools, time
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
DIR=[(1,0,0),(0,1,0),(0,0,1),(-1,0,0),(0,-1,0),(0,0,-1)]
def separable(P,Q,R):
    col={(a[0]-b[0],a[1]-b[1],a[2]-b[2]) for a in P for b in Q}
    if (0,0,0) in col: return False
    st=[(0,0,0)];seen={(0,0,0)}
    while st:
        v=st.pop()
        for d in DIR:
            w=(v[0]+d[0],v[1]+d[1],v[2]+d[2])
            if max(map(abs,w))>=R: return True
            if w not in col and w not in seen: seen.add(w);st.append(w)
    return False
def core(P,Q,R):
    P=list(P);Q=list(Q)
    for L in (P,Q):
        for c in list(L):
            L.remove(c)
            if not(P and Q) or separable(P,Q,R): L.append(c)
    return P,Q
def solve(box,k,limit,log=True):
    X,Y,Z=box;R=max(box)
    cells=list(itertools.product(range(X),range(Y),range(Z)));n=0
    v={}
    for c in cells:
        for p in range(3): n+=1;v[c,p]=n
    cl=[]
    add=lambda c,d:(c[0]+d[0],c[1]+d[1],c[2]+d[2])
    for c in cells:
        for p in range(3):
            for q in range(p): cl.append([-v[c,p],-v[c,q]])
    for p in range(3): cl.append([v[c,p] for c in cells])
    for ax in range(3): cl.append([v[c,p] for c in cells if c[ax]==0 for p in range(3)])
    w={}
    for c in cells:
        for d in DIR[:3]:
            e=add(c,d)
            if (e,0) not in v: continue
            for p in range(3):
                for q in range(3):
                    if p!=q:
                        n+=1;w[c,d,p,q]=n
                        cl+= [[-n,v[c,p]],[-n,v[e,q]],[n,-v[c,p],-v[e,q]]]
    for d in DIR[:3]:
        for p in range(3):
            cl.append([w[c,d,a,b] for (c,dd,a,b) in w if dd==d and a==p])
            cl.append([w[c,d,a,b] for (c,dd,a,b) in w if dd==d and b==p])
    for p in range(3):
        for q in range(p):
            sel=[]
            for d in DIR[:3]:
                for (a,b) in ((p,q),(q,p)):
                    n+=1;sel.append(n)
                    for key in w:
                        if key[1]==d and key[2]==a and key[3]==b: cl.append([-n,-w[key]])
            cl.append(sel)
    # neighbours within part unless single
    enc=CardEnc.atmost([v[c,p] for c in cells for p in range(3)],k,top_id=n,encoding=EncType.seqcounter)
    s=Cadical153(bootstrap_with=cl+enc.clauses);t0=time.time();it=0
    while True:
        it+=1
        if not s.solve(): return None,it
        m=set(x for x in s.get_model() if x>0)
        parts=[[c for c in cells if v[c,p] in m] for p in range(3)];new=[]
        for p in range(3):
            left=set(parts[p]);comps=[]
            while left:
                st=[left.pop()];comp=set(st)
                while st:
                    c=st.pop()
                    for d in DIR:
                        e=add(c,d)
                        if e in left: left.discard(e);comp.add(e);st.append(e)
                comps.append(comp)
            if len(comps)>1:
                for K in comps:
                    bd={add(c,d) for c in K for d in DIR}-K
                    bd=[v[e,pp] for e in bd for pp in range(3) if (e,pp) in v and pp==p]
                    for pp in range(3):
                        bdp=[v[e,pp] for e in ({add(c,d) for c in K for d in DIR}-K) if (e,pp) in v]
                        for K2 in comps:
                            if K2 is K: continue
                            for u in list(K)[:3]:
                                for u2 in list(K2)[:3]: new.append([-v[u,pp],-v[u2,pp]]+bdp)
        if not new:
            for p in range(3):
                for q in range(p):
                    if not separable(parts[p],parts[q],R):
                        A,B=core(parts[p],parts[q],R)
                        for a in range(3):
                            for b in range(3):
                                if a!=b: new.append([-v[c,a] for c in A]+[-v[c,b] for c in B])
        if not new: return parts,it
        for c in new: s.add_clause(c)
        if log and it%500==0: print(it,round(time.time()-t0),flush=True)
        if time.time()-t0>limit: return 'timeout',it
if __name__=='__main__':
    box=tuple(map(int,sys.argv[1].split('x')));k=int(sys.argv[2]);lim=float(sys.argv[3])
    while True:
        t=time.time();r,it=solve(box,k,lim);print(box,'at most',k,':',r if not isinstance(r,list) else 'found %d'%sum(map(len,r)),it,round(time.time()-t,1),flush=True)
        if not isinstance(r,list): break
        for y in range(box[1]):
            pass
        for z in range(box[2]):
            for y in range(box[1]):
                print(''.join(next(('ABC'[p] for p in range(3) if (x,y,z) in r[p]),'.') for x in range(box[0])),end=' ')
            print()
        k=sum(map(len,r))-1
