import itertools,time,sys
from vis import cubes,closure,invisible,wind
from vis3 import search
def homology(cells,bd,p):
    """betti numbers over GF(p); cells: dict cell->dim ; bd(cell) -> list of (coef, face) with faces inside cells"""
    top=max(cells.values()); rank=[0]*(top+2); cnt=[0]*(top+2)
    for c,d in cells.items(): cnt[d]+=1
    killed=set()
    for d in range(top,0,-1):
        piv={}
        for c in cells:
            if cells[c]!=d or c in killed: continue
            col={}
            for s,f in bd(c):
                if f in cells: col[f]=(col.get(f,0)+s)%p
            col={k:v for k,v in col.items() if v}
            while col:
                m=max(col)
                if m not in piv: break
                q=piv[m]; k=(-col[m]*pow(q[m],p-2,p))%p
                for f,v in q.items():
                    w=(col.get(f,0)+k*v)%p
                    if w: col[f]=w
                    else: col.pop(f,None)
            if col:
                piv[max(col)]=col; rank[d]+=1
    return [cnt[d]-rank[d]-rank[d+1] for d in range(top+1)]
def cdim(c): return sum(x%2 for x in c)
def cbd(c):
    s=1
    for i,x in enumerate(c):
        if x%2:
            yield s,c[:i]+(x+1,)+c[i+1:]
            yield -s,c[:i]+(x-1,)+c[i+1:]
            s=-s
def test(path):
    cs=cubes(path)
    lo=[min(c[i] for c in cs) for i in range(3)];hi=[max(c[i] for c in cs)+1 for i in range(3)]
    F=closure(cs); H=F|set(invisible(cs,lo,hi))
    H=set(H)
    # closed?
    for c in H:
        for s,f in cbd(c): assert f in H
    b2=homology({c:cdim(c) for c in H},cbd,2)
    return b2,H,lo,hi
if __name__=="__main__":
    t0=time.time()
    P=[(0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,1,1),(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,2,0),(0,2,0),(-1,2,0),(-1,1,0),(-1,0,0)]
    b,H,lo,hi=test(P); print(b,len(H),lo,hi, any(c[0]==3 and c[1]==3 for c in H))
    for box in ([(-1,1),(-1,2),(0,1)],[(-1,1),(0,2),(0,2)]):
        for k,path in search(14,box):
            b,H,lo,hi=test(path)
            if b[:3]==[1,1,0] and not any(c[0]==3 and c[1]==3 for c in H): print(k,b,path,lo,hi,len(H),flush=True)
    print(time.time()-t0)
