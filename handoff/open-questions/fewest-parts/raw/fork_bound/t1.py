from core import *
n,P=fromcovers('lWmUanrbRQHV','lW la lR WU WH mU mV aH nR rb rQ bR RH QH QV'.split())
for k in (2,3):
    for m in('dim','ip','good'): print(k,m,bool(solve(n,P,k,m)))
print('sep',bool(solve(n,P,2,'ip',separate=True)))
rng=random.Random(int(sys.argv[1])); t0=time.time(); st={}
while time.time()-t0<float(sys.argv[2]):
    n=rng.randint(12,22); p=rng.choice([.02,.05,.1,.2,.4])
    perm,P=randP(n,p,rng)
    Q=[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)]
    check_ip(n,P,Q)
    d3=bool(solve(n,P,3,'dim'))
    g2=bool(solve(n,P,2)); g3=g2 or d3 or bool(solve(n,P,3))
    key=(n//4*4,'dim<=3' if d3 else 'dim>3','g2' if g2 else '--','g3' if g3 else 'NOT3')
    st[key]=st.get(key,0)+1
    if not g3: print('FOUND',n,[(i,j) for i in range(n) for j in range(n) if P[i][j]],flush=True)
for k in sorted(st): print(k,st[k])
