# same pairwise factorization test over F_p with signs
import sys,pickle,itertools
from a import cs,faces,n
p=int(sys.argv[1])
bit=lambda f:[b for b in range(n) if f>>b&1]
deg=[len(bit(f))-1 for f in faces];ix={f:i for i,f in enumerate(faces)}
def bd(i):
    f=faces[i];v=bit(f);r={}
    if len(v)==1: return {-1:1}   # augmentation
    for k,b in enumerate(v): r[ix[f^(1<<b)]]=(1 if k%2==0 else p-1)
    return r
BD=[bd(i) for i in range(len(faces))]
def add(x,y,c):
    z=dict(x)
    for k,v in y.items():
        t=(z.get(k,0)+c*v)%p
        if t: z[k]=t
        else: z.pop(k,None)
    return z
def reduce_(B,v,t):
    while v:
        h=max(v)
        if h not in B: return v,t
        w,s=B[h];c=(-v[h]*pow(w[h],-1,p))%p
        v=add(v,w,c);t=add(t,s,c)
    return v,t
H={}
def hom(c,d):
    if (c,d) in H: return H[c,d]
    B={};ker=[]
    for i in range(len(faces)):
        if c>>i&1 and deg[i]==d:
            v,t=reduce_(B,BD[i],{i:1})
            if v: B[max(v)]=(v,t)
            else: ker.append(t)
    C={}
    for i in range(len(faces)):
        if c>>i&1 and deg[i]==d+1:
            v,_=reduce_(C,BD[i],{})
            if v: C[max(v)]=(v,{})
    bas=[]
    for z in ker:
        v,t=reduce_(C,z,{})
        if v: C[max(v)]=(v,add(t,{len(bas):1},1)); bas.append(z)
    H[c,d]=(bas,C);return H[c,d]
def coord(c,d,z):
    bas,C=hom(c,d)
    v,t=reduce_(C,z,{})
    assert not v
    return {k:(-x)%p for k,x in t.items()}
def solv(eqs):
    B={}
    for e in eqs:
        while True:
            ks=[k for k in e if k!='c']
            if not ks:
                if e: return False
                break
            h=max(ks)
            if h not in B: B[h]=e;break
            e=add(e,B[h],(-e[h]*pow(B[h][h],-1,p))%p)
    return True
def possible(K,L):
    if K&~L==0: return True
    for d in range(3):
        bK,bL=hom(K,d)[0],hom(L,d)[0]
        eqs=[]
        for A in cs:
            if A&~K: continue
            U=A|L
            bA,bU=hom(A,d)[0],hom(U,d)[0]
            if not bA or not bU: continue
            j=[coord(U,d,z) for z in bL]
            for z in bA:
                i=coord(K,d,z);t=coord(U,d,z)
                for r in range(len(bU)):
                    e={}
                    for c,x in i.items():
                        for q in range(len(bL)):
                            if r in j[q]: e=add(e,{(q,c):1},x*j[q][r])
                    if r in t: e=add(e,{'c':1},-t[r])
                    if e: eqs.append(e)
        if not solv(eqs): return False
    return True
N={(K,L) for K in cs for L in cs if not possible(K,L)}
_,N2,_=pickle.load(open("d.pkl","rb"))
print("p",p,"impossible",len(N),"same as F2 table:",N==set(N2))
