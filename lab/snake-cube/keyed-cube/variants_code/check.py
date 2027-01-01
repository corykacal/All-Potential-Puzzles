# independent check: cube as a set of (direction,label); no tables shared with the C++ search
from collections import deque
rows=["5..2","0...",".###","1.34"]; NAME="star,flower,disc,square,plus,clover".split(',')
home={(0,0,-1):0,(0,1,0):1,(0,-1,0):2,(1,0,0):3,(-1,0,0):4,(0,0,1):5}
D={'E':(1,0,lambda v:(v[2],v[1],-v[0])),'W':(-1,0,lambda v:(-v[2],v[1],v[0])),'N':(0,1,lambda v:(v[0],v[2],-v[1])),'S':(0,-1,lambda v:(v[0],-v[2],v[1]))}
g={(x,3-r):ch for r,row in enumerate(rows) for x,ch in enumerate(row)}
def mv(st,d):
  p,c,got=st;dx,dy,f=D[d];q=(p[0]+dx,p[1]+dy)
  if g.get(q,'#')=='#':return None
  c=frozenset((f(v),i) for v,i in c);dn=dict(c)[(0,0,-1)];k=g[q]
  if k!='.' and int(k) not in got:
    if int(k)!=dn:return None
    got=got|{dn}
  return q,c,got
cube=dict(home)
for yaw in range(4):
  s=((0,2),frozenset(cube.items()),frozenset({0}));Q=deque([s]);par={s:None};u=None;end=None
  while Q:
    u=Q.popleft()
    if len(u[2])==6 and end is None:end=u
    for d in D:
      t=mv(u,d)
      if t and t not in par:par[t]=(u,d);Q.append(t)
  w='';u=end
  while par[u]:u,d=par[u];w=d+w
  st=s;out=''
  for d in w:
    n=mv(st,d);out+=d
    if len(n[2])>len(st[2]):out+='('+NAME[next(iter(n[2]-st[2]))]+') '
    st=n
  print('north:',NAME[cube[(0,1,0)]],'| rolls',len(w),'| states',len(par),'|',out)
  cube={(-v[1],v[0],v[2]):i for v,i in cube.items()}
