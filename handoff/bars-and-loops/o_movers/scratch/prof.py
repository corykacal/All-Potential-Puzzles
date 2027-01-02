import sys,time
sys.path.insert(0,'/home/user/swarm/o_movers/lab')
import test_one_body as t
for name in ('SPHERE','PLANE','HAT','TORUS','S3'):
    P=t.make(getattr(t,name)); a=time.time(); full,kept=t.complex_of(P); b=time.time(); r=t.collapse(full,kept)==kept; c=time.time(); n,w=t.relators(P); d=time.time()
    print(name,len(full),len(kept),r,round(b-a,2),round(c-b,2),round(d-c,2))
