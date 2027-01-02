import sys,re
src=open('t4.py').read().split("# key yaw")[0]; exec(src)
def tilted(u,pl=(0,0)):
    q=Q(pl,2*v,u[3]*g,0,0); q[3,0]=u[0]*g; q[3,1]=u[1]; q[3,5]=-u[2]; q[0,0]+=u[4]*g; q[1,0]+=u[4]*g;return q
def opt(f,u0,sc,it=160):
    sim=[u0]+[u0+d for d in np.diag(sc)]
    r=minimize(f,u0,method='Nelder-Mead',options=dict(initial_simplex=sim,maxiter=it)); return r.x,-r.fun*g
fe=lambda u:-min(w.clear(tilted(u)),w.clear(tilted(u,(1,1))))/g
best=max((opt(fe,np.array([0,-.5,(1-4*g)/20*z,s,0]),[.5,.15,.003,.3,.1]) for z in (1.15,1.5) for s in(.3,.7)),key=lambda r:r[1])
ue,ce=best; ue[4]=0; ce=-fe(ue)*g; print('end pose',ue,ce)
us=np.array([0,-1,0,ue[3],0]); ways=[us]; cur=us; K=12
# continuation backwards from the end pose: y and yaw prescribed, x shift / extra y / yaw polished
rev=[ue]; 
for j in range(1,K):
    t=1-j/K; base=us+(ue-us)*t; c0=rev[-1].copy()
    def f(p):
        u=base.copy(); u[0]=p[0]; u[1]+=p[1]*g; u[2]+=p[2]*.01; u[4]=p[3]; return -w.clear(tilted(u))/g
    p,c=max((opt(f,np.array([c0[0]if s else 0,0,0,0]),[.4,.2,.1,.3],120) for s in (0,1)),key=lambda r:r[1])
    u=base.copy(); u[0]=p[0]; u[1]+=p[1]*g; u[2]+=p[2]*.01; u[4]=p[3]; rev.append(u); print(round(t,2),u.round(4),round(c,5),flush=True)
ways=[us]+rev[::-1]
Qs=[qa]+[tilted(u) for u in ways]+[tilted(ue,(1,1))]
# last stretch: untilt with the comb going in, plates at (1,1)
q=Qs[-1].copy(); q[2,1]=1-.3*g; Qs.append(q)        # comb into the dock while the key stays
Qs.append(qz)
low=9;ok=True
for a,c in zip(Qs,Qs[1:]):
    r=w.certify(a,c); low=min(low,r[1])
    if not r[0]: ok=False; print('fail',r,w.clear(a+(c-a)*r[3],detail=True),flush=True)
print('ALL',ok,low); np.save('ub_path_%g.npy'%g,np.array(Qs))
