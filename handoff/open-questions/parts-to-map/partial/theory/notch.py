# printed tray with a recess in the middle of a wall: an extra stop where the tight puzzle has none
import itertools, classes
def build(cell,e):
    c=cell; B=10*c
    wall=[(-B,-B,0,B),(-B,-B,B,0),(-B,3*c,B,B),(3*c,-B,B,c),(3*c,2*c,B,B),(4*c,-B,B,B)]
    sh=lambda b:tuple(v+e for v in b[:2])+tuple(v-e for v in b[2:])
    sq=(0,0,c,c)
    return [[sh(b) for b in wall],[sh(sq)],[sh(sq)]]
# local check: signature by weak orders at chosen points
def sig(parts,t,dim=2,M=1000):
    n=len(parts)-1; W=classes.weak(n); dirs=list(itertools.product(W,repeat=dim))
    P=[[tuple(v*M for v in b) for b in p] for p in parts]
    def legal(t):
        for i in range(n+1):
            for j in range(i+1,n+1):
                for a in P[i]:
                    for b in P[j]:
                        if all(a[k]+t[i][k]<b[k+dim]+t[j][k] and b[k]+t[j][k]<a[k+dim]+t[i][k] for k in range(dim)): return False
        return True
    T=((0,0),)+tuple(tuple(round(v*M) for v in p) for p in t)
    assert legal(T),t
    return {d for d in dirs if legal(tuple(tuple(T[i][k]+d[k][i] for k in range(dim)) for i in range(n+1)))}
def free(parts,t):
    "freedom = dimension of {w : T+w=T}, tested along weak-order directions"
    import sympy
    s=sig(parts,t); M=1000; rows=[]
    for d in s:
        y=[tuple(t[i-1][k]+d[k][i]/M*1 for k in range(2)) for i in (1,2)]
        try: 
            if sig(parts,y)==s: rows.append([d[k][i] for i in (1,2) for k in (0,1)])
        except AssertionError: pass
    return sympy.Matrix(rows).rank() if rows else 0
T=build(12,0); D=build(12,1)
print('tight, C half way along the wall, A in recess: freedom', free(T,[(24,12),(36,12)]), 'just below', free(T,[(24,6),(36,12)]), 'same T', sig(T,[(24,12),(36,12)])==sig(T,[(24,6),(36,12)])==sig(T,[(24,20),(36,12)]))
print('printed: freedom at notch corner', free(D,[(28,14),(38,14)]), free(D,[(28,10),(38,14)]), 'on wall', free(D,[(26,6),(38,14)]))
