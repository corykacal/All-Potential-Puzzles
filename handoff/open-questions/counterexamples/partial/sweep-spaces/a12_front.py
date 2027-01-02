# growing_front: scalar optimum by dynamic program over half-grid poses, from the guide table
import itertools,random,time
from fractions import Fraction as Q
half=[Q(i,2) for i in range(7)]
def ok(o,s,x,y):
    if o=='F':return 2<=s and x<=1 and y>=2
    if o=='R':return s<=1 and x<=1 and y>=2
    if o=='P':return s>=2 and x>=s and y>=2
    if o=='Q':return s>=2 and x<=1 and y<=s-2
def opt(word,t,grid):
    PO={o:[(s,x,y) for s in grid for x in grid for y in grid if ok(o,s,x,y)] for o in 'FRPQ'}
    cur={(0,0,0):Q(0)}
    for o in word:
        cur={p:min(c+(3*abs(p[0]-q[0])+abs(p[1]-q[1])+t*abs(p[2]-q[2]))/2 for q,c in cur.items()) for p in PO[o]}
    return min(c+(3*p[0]+p[1]+t*p[2])/2 for p,c in cur.items())+len(word)+2
def build(edges):
    w='F'
    for j,(u,v) in enumerate(edges):
        p,q=u+2*v,u+v;T=Q(p,q);b=Q(0);P=p-3;Qn=q;s=''
        while P or Qn:
            if P and b>=1:s+='P';b-=1;P-=1
            else:s+='Q';b+=T;Qn-=1
        if j:w+='R'
        w+='F'.join(s)
    return w+'F'
def form(edges,t):
    L=2*sum(2*u+3*v-3 for u,v in edges)+1;k=len(edges);n=sum(u+2*v-3 for u,v in edges);m=sum(u+v for u,v in edges)
    return L+2+3*(k+1)+n+(n>0)+t*(m+2)+sum(min((u+v)*t,u+2*v) for u,v in edges)
print(build([(2,1),(1,2)]),build([(1,1)]))
random.seed(2);t0=time.time();c=0
while time.time()-t0<80:
    E=[(random.randint(1,4),random.randint(1,4)) for _ in range(random.randint(1,3))]
    w=build(E); t=1+Q(random.randint(0,12),12)
    assert len(w)==2*sum(2*u+3*v-3 for u,v in E)+1
    a=opt(w,t,half)
    if a!=form(E,t):print('MISMATCH',E,t,a,form(E,t));break
    c+=1
print('words checked',c)
