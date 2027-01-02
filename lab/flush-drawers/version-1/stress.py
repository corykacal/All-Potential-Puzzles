"""Strength and fit estimates for version 1 parts. py -3 -B lab/flush-drawers/version-1/stress.py out.json   (out.json from dump.js beside it)
Needs numpy, scipy, trimesh, shapely and manifold3d. Geometry comes from the part meshes. Force figures are beam and plate estimates, not test data."""
import json,sys,itertools,math
import numpy as np,trimesh,shapely,shapely.affinity as A,manifold3d as m3
from shapely.geometry import Polygon,box
from scipy import ndimage
GROW=.1        # every face prints this far oversize => parts 0.2 mm larger
ZS=22.;XY=50.  # PLA strength across layers / along filaments, MPa (conservative literature range)
PUSH=40.       # firm push, N
MU=.35
def fem(g,pin,R,i,nx,ny,m,off,P,t):
    import scipy.sparse as sp,scipy.sparse.linalg as la
    h=.5;E=2800.;nu=.35;x0,y0,x1,y1=g.bounds;NX=int(round((x1-x0)/h));NY=int(round((y1-y0)/h))
    X,Y=np.meshgrid(x0+(np.arange(NX)+.5)*(x1-x0)/NX,y0+(np.arange(NY)+.5)*(y1-y0)/NY,indexing='ij');S=shapely.contains_xy(g,X,Y)
    D=E/(1-nu*nu)*np.array([[1,nu,0],[nu,1,0],[0,0,(1-nu)/2]])
    def B(a,b):
        dx=np.array([-(1-b),1-b,b,-b])/h;dy=np.array([-(1-a),-a,a,1-a])/h;M=np.zeros((3,8));M[0,::2]=dx;M[1,1::2]=dy;M[2,::2]=dy;M[2,1::2]=dx;return M
    gp=(.5-.5/3**.5,.5+.5/3**.5);K=sum(B(a,b).T@D@B(a,b) for a in gp for b in gp)*h*h/4*t
    ex,ey=np.nonzero(S);nid=lambda a,b:a*(NY+1)+b
    en=np.stack([nid(ex,ey),nid(ex+1,ey),nid(ex+1,ey+1),nid(ex,ey+1)],1);dof=np.stack([2*en,2*en+1],2).reshape(len(ex),8)
    nn=(NX+1)*(NY+1);I=np.repeat(dof,8,1).ravel();J=np.tile(dof,(1,8)).ravel();A_=sp.csc_matrix((np.tile(K.ravel(),len(ex)),(I,J)),(2*nn,2*nn))
    used=np.zeros(2*nn,bool);used[dof.ravel()]=1;gx=np.repeat(np.arange(NX+1),NY+1);gy=np.tile(np.arange(NY+1),NX+1);fix=np.zeros(2*nn,bool)
    fix[0::2]=fix[1::2]=(gx==0)|(gx==NX);fix[1::2]|=(gy==0)|(gy==NY);fr=np.nonzero(used&~fix)[0];lu=la.splu(A_[fr][:,fr])
    cx,cy=x0+(ex+.5)*h,y0+(ey+.5)*h;worst=(1e9,None,0,0);cnt=0
    for j in range(ny):
        pj=min((q for q in shapely.get_parts(pin[j])),key=lambda q:abs(q.centroid.y-g.centroid.y+off(nx+j,(m-1)/2)[1]))
        for u,v in itertools.product(range(m),repeat=2):
            if not R[j][u,v]:continue
            c=np.array([pj.centroid.x-off(i,u)[0],pj.centroid.y+off(nx+j,v)[1]])
            for ax,sg in itertools.product((0,1),(-1,1)):
                e=np.zeros(2);e[ax]=sg;n=c+e*P
                # first solid cells met by the middle 2 mm of the pin
                al=(cx-c[0])*e[0]+(cy-c[1])*e[1];la_=(cx-c[0])*e[1]+(cy-c[1])*e[0];k=(al>0)&(al<P)&(abs(la_)<1)
                if not k.any():continue
                f0=al[k].min();el=np.nonzero(k&(al<f0+.6*h))[0]
                F=np.zeros(2*nn)
                for q in el:F[2*en[q]+ax]+=sg*40./len(el)/4
                U=np.zeros(2*nn);U[fr]=lu.solve(F[fr]);s=(U[dof]@B(.5,.5).T)@D.T
                # 1.5 mm average: PLA yields locally, and a grid corner is singular
                G=np.zeros((3,NX,NY));G[:,ex,ey]=s.T;W=ndimage.uniform_filter(S.astype(float),3);G=np.array([ndimage.uniform_filter(a,3) for a in G])/np.maximum(W,1e-9)
                vm=np.sqrt(G[0]**2-G[0]*G[1]+G[1]**2+3*G[2]**2)[ex,ey];vm[(cx-c[0]-e[0]*f0)**2+(cy-c[1]-e[1]*f0)**2<4]=0
                cnt+=1;r=40*XY/vm.max()
                if r<worst[0]:worst=(r,(j,u,v,'xy'[ax],sg),0,float(abs(U).max()))
    return worst[0],worst[1],cnt,worst[3]
def run(src):
    d=json.load(open(src));p,q=d['p'],d['q'];P,m,nx,ny=q['pitch'],p['m'],p['nx'],p['ny'];n=nx+ny;home=p['home'];closed=bool(p.get('closed'))
    T={t['name']:trimesh.Trimesh(t['v'],t['f'],process=False) for t in d['parts']}
    M={k:m3.Manifold(m3.Mesh(np.asarray(t.vertices,np.float32),np.asarray(t.faces,np.uint32))) for k,t in T.items()}
    U=[f'Upper bar {i+1}' for i in range(nx)];L=['Lower bar '+'ABCDEF'[j] for j in range(ny)];bars=U+L
    bad=[];info={}
    def sl(k,z):
        s=T[k].section([0,0,1],[0,0,z])
        if s is None:return Polygon()
        g=Polygon()
        for c in s.discrete:g=g.symmetric_difference(Polygon(c[:,:2]))   # even-odd fill
        return g.buffer(0)
    zb={k:T[k].bounds for k in T}
    zmid=zb[U[0]][0][2]+2.5
    plate=[sl(k,zmid) for k in U];pin=[sl(k,zmid) for k in L];sx,sy=q['sx'],q['sy']

    off=lambda k,v:((v-home[k])*P*sx,0) if k<nx else (0,(v-home[k])*P*sy)
    # 1. Every legal single-bar move between seats, mid-push, in full 3D, for every pair (not only the solution).
    R=[[np.ones((m,m),bool) if p['rule'][i*ny+j] is None else np.array(p['rule'][i*ny+j],bool).reshape(m,m) for j in range(ny)] for i in range(nx)]
    vol=lambda a,b,da,db:(M[a].translate((*da,0))^M[b].translate((*db,0))).volume()
    c=0
    for i,j in itertools.product(range(nx),range(ny)):
        r=R[i][j]
        for u,v in itertools.product(np.arange(0,m-.99,.25),range(m)):
            a,b=math.floor(u),min(m-1,math.ceil(u))
            if r[a,v] and r[b,v]:
                c+=1
                if vol(U[i],L[j],off(i,u),off(nx+j,v))>1e-3:bad.append(('mid-push hit',U[i],L[j],u,v))
            if r[v,a] and r[v,b]:
                c+=1
                if vol(U[i],L[j],off(i,v),off(nx+j,u))>1e-3:bad.append(('mid-push hit',U[i],L[j],v,u))
    for k in range(n):
        for v in np.arange(0,m-.99,.25):
            for f in('Tray','Cover'):
                c+=1
                if vol(bars[k],f,off(k,v),(0,0))>1e-3:bad.append(('frame hit',bars[k],f,v))
            for o in range(n):   # parallel neighbours, both anywhere
                if o>k and (o<nx)==(k<nx):
                    for w in range(m):
                        if vol(bars[k],bars[o],off(k,v),off(o,w))>1e-3:bad.append(('neighbour hit',bars[k],bars[o]))
    info['solid_tests']=c
    # 2. Whole configuration space as an image: reachable seats with worst print errors, both ways.
    SUB=8;N=(m-1)*SUB+1;side=q['clear']
    def reach(relation):
        al=np.ones((N,)*n,bool)
        for i,j in itertools.product(range(nx),range(ny)):
            s=[1]*n;s[i]=s[nx+j]=N;al&=relation(i,j).reshape(s)
        lab,_=ndimage.label(al);h=tuple(x*SUB for x in home)
        return (lab==lab[h])[(slice(None,None,SUB),)*n] if lab[h] else np.zeros((m,)*n,bool)
    def rel(g,slop):
        def f(i,j):
            pl=plate[i].buffer(g,join_style='mitre');pn=pin[j].buffer(g,join_style='mitre')
            if slop:   # the pin may sit anywhere in the side play of both bars (independently per pin: over-generous)
                pn=pin[j].buffer(g)
            shapely.prepare(pl);o=np.zeros((N,N),bool)
            pl2=pl if not slop else None
            for a,b in itertools.product(range(N),repeat=2):
                du=off(i,a/SUB)[0];dv=off(nx+j,b/SUB)[1]
                if slop:
                    o[a,b]=any(pl.intersection(A.translate(pn,-du+ex*slop,dv+ey*slop)).area<1e-6 for ex in(-1,-.5,0,.5,1) for ey in(-1,-.5,0,.5,1))
                else:o[a,b]=pl.intersection(A.translate(pn,-du,dv)).area<1e-6
            return o
        return f
    want=reach(rel(0,0));info['seats']=int(want.sum())
    if want.sum()!=p['states']:bad.append(('reachable seats',int(want.sum()),p['states']))
    big=reach(rel(GROW,0))
    if (want&~big).any():bad.append(('0.2 mm larger parts lose states',int((want&~big).sum())))
    loose=reach(rel(-GROW,side+GROW))
    if (loose&~want).any():bad.append(('0.2 mm smaller, sloppy parts open a shortcut',int((loose&~want).sum())))
    # 3. Clearances measured on solids.
    def gap(a,b,z):return sl(a,z).distance(sl(b,z))
    zl=zb[L[0]][0][2]+.5;foot=zb[L[0]][0][2]+.05;zu=zb[U[0]][0][2]+.5;uf=zb[U[0]][0][2]+.05
    g={'lower':min(gap(k,'Tray',zl+2.5) for k in L),'lower_first_layer':min(gap(k,'Tray',foot+.0) if q['floor']<foot else 9 for k in L),'upper':min(gap(k,'Cover',zu+1) for k in U),'upper_first_layer':min(gap(k,'Cover',uf+.06) for k in U)}
    info['side_gap_mm']={k:round(float(v),2) for k,v in g.items()}
    if min(g['lower'],g['upper'])-2*GROW<.1:bad.append('bars bind when 0.2 mm larger')
    if min(g['lower_first_layer'],g['upper_first_layer'])-2*GROW-.2<.1:bad.append('bars bind with 0.2 mm first-layer squish per side')
    # Stack heights: bar thicknesses against the channel, and whether they are whole 0.2 mm layers.
    zA,zB=q['zA'],q['zB'];tpin=zb[L[0]][1][2]-zb[L[0]][0][2]
    zf=q['floor']-zb[L[0]][0][2]                  # drop so lower bar rests on floor
    info['z']=dict(lower=round(zA-q['floor']-q['low'],2),upper=round(zB-zA-q['high'],2),pin_to_cover_when_resting=round(zB-(q['floor']+tpin),2),pin_engaged_worst=round(q['floor']+tpin-zA-(zB-zA-q['high']),2))
    if info['z']['pin_engaged_worst']<2.5:bad.append('pin can climb')
    if info['z']['pin_to_cover_when_resting']<.35:bad.append('pin top rubs cover with 0.2 mm z error')
    lay=[k for k,h in dict(floor=q['floor'],low=q['low'],high=q['high'],zA=zA,cover=q['top']-zA).items() if abs(h/.2-round(h/.2))>1e-6]
    if lay:bad.append(('heights not whole 0.2 mm layers',lay))
    # 4. Yaw and friction lock, with each bar at the far end of its travel, from mesh extents.
    yaw=[]
    for k in range(n):
        ax=0 if k<nx else 1;f='Cover' if k<nx else 'Tray';b=zb[bars[k]][:,ax];F=zb[f][:,ax]
        if closed:b=np.array([b[0],b[1]-9 if ax==0 else b[1]]);b[0]+=9 if ax else 0
        wd=np.ptp(zb[bars[k]][:,1-ax]);G=min(min(b[1]+s,F[1])-max(b[0]+s,F[0]) for s in(sum(off(k,0)),sum(off(k,m-1))))
        yaw.append((G,wd,math.degrees(2*side/G),2*side/G*(m-1)/2*P,G/(2*MU)/(wd/2)))
    w=min(yaw);info['yaw']=dict(guide_mm=round(w[0],1),width=round(w[1],1),guide_over_width=round(w[0]/w[1],2),yaw_deg=round(w[2],2),pin_shift_mm=round(w[3],2),friction_lock_margin=round(w[4],1))
    if w[4]<1.5:bad.append('bar can friction-lock on an edge push')
    slack=(q['lane']-np.ptp(np.array(max(pin[0].geoms,key=lambda a:a.area).exterior.coords)[:,0]))/2 if hasattr(pin[0],'geoms') else 0
    tol=slack-2*GROW-w[3];info['align_mm']=dict(nominal=round(float(slack),2),after_print_error_and_yaw=round(float(tol),2),share_of_pitch=round(float(2*slack/P),2))
    if tol<.3:bad.append(('alignment window under 0.3 mm after print error and yaw',round(float(tol),2)))
    # 5. Strength. Pin root bending across layers; weakest way to snap a wall island in plane.
    def modulus(g):
        x,y=np.array(g.exterior.coords).T;x=x-g.centroid.x;y=y-g.centroid.y;cr=x[:-1]*y[1:]-x[1:]*y[:-1]
        return abs((cr*(x[:-1]**2+x[:-1]*x[1:]+x[1:]**2)).sum())/12/abs(x).max()
    zt=q['floor']+.15;pz=sl(L[0],zb[U[0]][0][2]+1);one=min(pz.geoms,key=lambda a:a.area);arm=(zA-q['floor']-q['low'])+q['high']/2
    info['pin']=dict(width=round(float(np.ptp(np.array(one.exterior.coords)[:,0])),2),snap_force_N=round(ZS*modulus(one)/arm),snap_if_pushed_at_tip_N=round(ZS*modulus(one)/(arm+q['high']/2-.8)))
    if info['pin']['snap_if_pushed_at_tip_N']<PUSH:bad.append(('pin snaps below firm push at tip',info['pin']['snap_if_pushed_at_tip_N']))
    # Plane-stress finite elements on every upper bar: push each wall the pin can meet, 0.5 mm cells.
    w=min((fem(plate[i],pin,R[i],i,nx,ny,m,off,P,q['high']) for i in range(nx)),key=lambda t:t[0])
    info['wall']=dict(break_force_N=round(w[0]),at=w[1],load_cases=w[2],give_at_40N_mm=round(w[3],2))
    if w[0]<1.5*PUSH:bad.append(('wall breaks under 1.5 x firm push',round(w[0])))
    # 6. Pegs can be driven out from below; prints fit beds.
    for k in range(1,5):
        c=T[f'Peg {k}'].bounds.mean(0);s=sl('Tray',.6)
        if s.buffer(-0).intersection(shapely.Point(c[0],c[1]).buffer(1.2)).area>1e-6:bad.append('blind peg hole: cover cannot be opened by hand');break
    sz={t['name']:sorted(t['size'][:2]) for t in d['parts']};mx=max(sz.values(),key=lambda s:s[1]);info['largest_mm']=[round(x,1) for x in mx]
    info['bed']={b:all(s[1]<=b-4 and s[0]<=b-4 for s in sz.values()) for b in(180,220,256)}
    if not info['bed'][220]:bad.append('does not fit 220 bed')
    # 7. Gem: at every drawer position short of full travel the opening must be narrower than the gem.
    if 'Gem' in T:
        k=nx+p['gem'];h=T['Gem'].convex_hull.vertices;D=trimesh.creation.icosphere(3).vertices;need=float(np.ptp(h@D.T,axis=0).min())
        pk=box(-999,-999,999,999).intersection(Polygon(max(shapely.get_parts(sl(L[p['gem']],zb['Gem'][:,2].mean())),key=lambda a:a.area).interiors[0]))
        front=pk.bounds[1];edge=zb['Cover'][0][1];e=slack/P
        op=max(0,edge-(front-(m-2+e)*P));full=edge-(pk.bounds[3]-(m-1-e)*P)
        info['gem']=dict(smallest_width=round(need,1),opening_one_step_short=round(float(op),1),clear_of_frame_when_open=round(float(full),1))
        if op>need-1:bad.append(('gem can be worked out one step early',round(float(op),1),round(need,1)))
        if full<0:bad.append('gem not clear when open')
    # 8. Recessed bars with no knob need another way to be moved.
    if not closed:
        rec=(m-1-min(home))*P;hatch=sl('Tray',1.).area<.8*Polygon(sl('Tray',1.).convex_hull).area
        info['recess_mm']=rec
        if not hatch:bad.append(('lower bars recess %.0f mm into a %.1f mm slot with no other grip'%(rec,zA-q['floor'])))
    print(json.dumps(dict(design=src,ok=not bad,problems=bad[:12],problem_count=len(bad),**info),indent=1,default=str))
    return not bad
if __name__=='__main__':sys.exit(0 if all([run(s) for s in sys.argv[1:]]) else 1)
