# filled box: is there a group G with an infinitesimal rigid motion allowed but no axis slide?
import sys,random,itertools,time
from pysat.solvers import Cadical153
def test(n,a,w,conn=False):
    nx,ny,nz=n
    id={c:i+1 for i,c in enumerate(itertools.product(range(nx),range(ny),range(nz)))}
    cl=[];viol={}
    for (i,j,k),g in id.items():
        for d in range(3):
            q=[i,j,k];q[d]+=1;q=tuple(q)
            if q not in id: continue
            c=id[q]
            # v_d on face
            e,f=(d+1)%3,(d+2)%3
            p=[i,j,k]
            # v = a + w x p ; v_d = a_d + w_e p_f - w_f p_e
            vals=[a[d]+w[e]*(p[f]+s)-w[f]*(p[e]+t) for s in(0,1) for t in (0,1)]
            if max(vals)>0: cl.append([-g,c])   # g low in G => high in G
            if min(vals)<0: cl.append([g,-c])
            viol.setdefault((d,1),[]).append((g,c))   # g in G, c not
            viol.setdefault((d,-1),[]).append((c,g))
    nv=len(id)
    for key,ps in viol.items():
        big=[]
        for g,c in ps:
            nv+=1; cl+= [[-nv,g],[-nv,-c]]; big.append(nv)
        cl.append(big)
    with Cadical153(bootstrap_with=cl) as s:
        if s.solve():
            m=s.get_model(); return [c for c,i in id.items() if m[i-1]>0]
def main():
    random.seed(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time(); cnt=0;hit=0
    while time.time()-t0<T:
        n=tuple(random.randint(2,5) for _ in range(3))
        w=[random.choice([-3,-2,-1,0,1,2,3])for _ in range(3)]
        if random.random()<.5: w=[random.uniform(-1,1) for _ in range(3)]
        # axis through a random point, plus screw part
        c=[random.choice([random.randint(0,2*m)/2,random.uniform(-1,m+1)]) for m in n]
        h=random.choice([0,0,random.uniform(-3,3)])
        a=[-(w[1]*c[2]-w[2]*c[1])+h*w[0],-(w[2]*c[0]-w[0]*c[2])+h*w[1],-(w[0]*c[1]-w[1]*c[0])+h*w[2]]
        cnt+=1
        if not any(w): continue
        r=test(n,a,w)
        if r:
            hit+=1
            if hit<6: print(n,a,w,r,flush=True)
    print('tests',cnt,'hits',hit)
main()
