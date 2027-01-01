"""Independent check. Reads only world-space part meshes plus home/travel, recovers the rules from the
solids, solves the puzzle itself and tests collisions, travel and assembly. No generator code is used."""
import json,sys,itertools,collections
import numpy as np, trimesh, shapely
from shapely.geometry import Polygon
import manifold3d as m3
d=json.load(open(sys.argv[1]));p=d['p'];q=d['q'];P=q['pitch'];m=p['m'];nx,ny=p['nx'],p['ny'];n=nx+ny
T={t['name']:trimesh.Trimesh(t['v'],t['f'],process=False) for t in d['parts']}
bad=[]
for k,t in T.items():
    if not(t.is_watertight and t.is_winding_consistent and t.volume>0 and t.body_count==1):bad.append(('mesh',k))
def man(t):return m3.Manifold(m3.Mesh(np.asarray(t.vertices,np.float32),np.asarray(t.faces,np.uint32)))
M={k:man(t) for k,t in T.items()}
U=[f'Upper bar {i+1}' for i in range(nx)];L=['Lower bar '+'ABCDEF'[j] for j in range(ny)];bars=U+L
sx,sy=q['sx'],q['sy'];home=p['home']
def off(k,v):
    return ((v-home[k])*P*sx,0,0) if k<nx else (0,(v-home[k])*P*sy,0)
# Recover the relation from a horizontal slice through windows and pins.
z=(q['zA']+q['zB'])/2
def sl(t):
    s=t.section([0,0,1],[0,0,z]);pl,tf=s.to_2D(to_2D=np.eye(4)*1.0) 
    out=[]
    for g in pl.polygons_full:
        ext=(tf@np.c_[np.array(g.exterior.coords),np.zeros(len(g.exterior.coords)),np.ones(len(g.exterior.coords))].T).T[:,:2]
        ho=[(tf@np.c_[np.array(h.coords),np.zeros(len(h.coords)),np.ones(len(h.coords))].T).T[:,:2] for h in g.interiors]
        out.append(Polygon(ext,ho))
    return shapely.unary_union(out)
plate=[sl(T[k]) for k in U];pins=[sl(T[k]) for k in L]
e=(q['lane']-q['pin'])/2/P
cells=[]
for k in range(m):
    cells.append(('n',k));
    if k<m-1:cells.append(('m',k))
N=len(cells)
def samples(c): # closed "seated" interval, or the open stretch between two seats
    t,k=c;return np.linspace(k-e*.98,k+e*.98,3) if t=='n' else np.linspace(k+e*1.05,k+1-e*1.05,3)
def clear(i,j,u,v):
    a=off(i,u);b=off(nx+j,v);return shapely.affinity.translate(plate[i],*a[:2]).intersection(shapely.affinity.translate(pins[j],*b[:2])).area<1e-6
import shapely.affinity
free=np.zeros((nx,ny,N,N),bool)
for i in range(nx):
    for j in range(ny):
        for a,b in itertools.product(range(N),repeat=2):
            free[i,j,a,b]=any(clear(i,j,u,v) for u in samples(cells[a]) for v in samples(cells[b]))
rule=free[:,:,::2,::2]
for i in range(nx):
    for j in range(ny):
        r=p['rule'][i*ny+j];want=np.ones((m,m),bool) if r is None else np.array(r,bool).reshape(m,m)
        if (want!=rule[i,j]).any():bad.append(('rule differs from solid',i,j))
def comps(size,rel):
    allowed=np.ones((size,)*n,bool)
    for i in range(nx):
        for j in range(ny):
            s=[1]*n;s[i]=size;s[nx+j]=size;allowed&=rel[i,j].reshape(s)
    return allowed
def flood(al,src):
    D=-np.ones(al.shape,int);D[src]=0;Q=collections.deque([src])
    while Q:
        s=Q.popleft()
        for k in range(n):
            for st in(-1,1):
                t=list(s)
                while True:
                    t[k]+=st
                    if not 0<=t[k]<al.shape[0] or not al[tuple(t)]:break
                    if D[tuple(t)]<0:D[tuple(t)]=D[s]+1;Q.append(tuple(t))
    return D
al=comps(m,rule);D=flood(al,tuple(home))
fine=comps(N,free);F=flood(fine,tuple(2*h for h in home))
same=((F[(slice(None,None,2),)*n]>=0)==(D>=0)).all()
if not same:bad.append('continuous shortcut')
if p['kind']=='drawers':
    dep=min(D[s] for s in itertools.product(range(m),repeat=n) if D[s]>=0 and s[nx+p['gem']]==m-1)
    tgt=min((s for s in itertools.product(range(m),repeat=n) if D[s]>=0 and s[nx+p['gem']]==m-1),key=lambda s:D[s])
else:dep=D.max();tgt=tuple(p['far'])
if dep!=p['depth']:bad.append(('depth',int(dep),p['depth']))
if (D>=0).sum()!=p['states']:bad.append('state count')
# Replay with the solids, including frame.
path=[tgt]
while D[path[-1]]>0:
    s=path[-1]
    for t in itertools.product(range(m),range(n)):
        r=list(s);r[t[1]]=t[0];r=tuple(r)
        if D[r]==D[s]-1:
            lo,hi=sorted((s[t[1]],t[0]));ok=all(al[tuple(list(s[:t[1]])+[x]+list(s[t[1]+1:]))] for x in range(lo,hi+1))
            if ok:path.append(r);break
path=path[::-1]
fixed=['Tray','Cover']
def hit(a,b,da=(0,0,0),db=(0,0,0)):return (M[a].translate(da)^M[b].translate(db)).volume()>1e-3
poses=[]
for s,t in zip(path,path[1:]):
    k=[a!=b for a,b in zip(s,t)].index(True)
    poses.append((k,s,t))
step=max(1,len(poses)//24);tested=0
for k,s,t in poses[::step]:
    for f in(0,.25,.5,.75,1):
        v=list(s);v[k]=s[k]+(t[k]-s[k])*f;tested+=1
        for o in range(n):
            if o!=k and hit(bars[k],bars[o],off(k,v[k]),off(o,v[o])):bad.append(('hit',bars[k],bars[o],v))
        for o in fixed:
            if hit(bars[k],o,off(k,v[k])):bad.append(('hit',bars[k],o,v))
if not any(hit(bars[i],bars[nx+j],off(i,u),off(nx+j,v)) for i in range(nx) for j in range(ny) for u in range(m) for v in range(m) if not rule[i,j,u,v]):bad.append('walls do not block')
# Bars cannot leave: one pitch beyond either end must hit in every seated position that reaches it.
for k in range(n):
    for v,w in((0,-1),(m-1,m)):
        js=[(k,j+nx) for j in range(ny)] if k<nx else [(i,k) for i in range(nx)]
        for i,j in js:
            if p['rule'][i*ny+j-nx] is None:continue
            o=j if k==i else i
            for x in range(m):
                if not hit(bars[k],bars[o],off(k,w),off(o,x)):bad.append(('escapes',bars[k],w));break
# Assembly: stack straight down in order with everything home.
done=['Tray']
order=L+(['Gem'] if 'Gem' in T else [])+U+['Cover']+[f'Peg {k+1}' for k in range(4)]
for a in order:
    for h in(0,1,3,6,12,25):
        for b in done:
            if hit(a,b,(0,0,h)):bad.append(('assembly',a,b,h));
    done.append(a)
# Printing: no steep unsupported faces. Report overhang area by part in its printing pose.
rep={}
for t in d['parts']:
    nme=t['name'];g=T[nme];s=-1 if nme=='Cover' else 1
    nz=g.face_normals[:,2]*s;zz=g.triangles_center[:,2]*s;base=zz.min()
    if nme.startswith('Peg'):continue
    a=g.area_faces[(nz<-.75)&(zz>base+.05)].sum()
    if a>1:rep[nme]=round(float(a),1)
# Thinnest neck in each upper bar, by erosion.
neck=[]
for g in plate:
    w=.1
    while w<3 and shapely.get_num_geometries(g.buffer(-w))==1 and not g.buffer(-w).is_empty:w+=.1
    neck.append(round(2*w,1))
if 'Gem' in T:
    g=p['gem']+nx;up=lambda v:hit('Gem','Cover',tuple(np.add(off(g,v),(0,0,4))))
    if not all(up(v) for v in range(m-1)):bad.append('gem lifts out early')
    if up(m-1):bad.append('gem still trapped when open')
print(json.dumps(dict(design=sys.argv[1],ok=not bad,problems=bad[:8],depth=int(dep),states=int((D>=0).sum()),continuous_same=bool(same),poses=tested,overhang_mm2=rep,neck_mm=neck,size=[round(q['x1']-q['x0'],1),round(q['y1']-q['y0'],1),round(q['top'],1)],slack_mm=round(e*P,2)),default=str))
