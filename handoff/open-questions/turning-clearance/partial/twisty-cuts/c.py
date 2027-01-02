import sys;sys.path.insert(0,'/tmp/w/twisty-cuts/lab')
import ball_cuts as b, time
for n,m,s in ((4,6,'-1/9'),(4,6,'-1/5'),(4,6,'-1/4'),(4,5,'-1/2')):
    B=b.Ball(n,m,s);t=b.two_letter(B)
    for g in (1,.3,.1,.01,1e-3):
        t0=time.time();print(n,m,s,t,g,b.certify(B,t[0]-g,most=40000),round(time.time()-t0,1),flush=True)
