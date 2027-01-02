# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys, time
sys.path.insert(0,'lab')
import ball_card as bc
def closed(T):
    E={}
    for t in T:
        for i in range(3):
            e=(t[i],t[(i+1)%3]); E[e]=E.get(e,0)+1
    bad=[e for e,c in E.items() if c!=1 or E.get((e[1],e[0]),0)!=1]
    v=sum(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]) for a,b,c in T)
    deg=0
    for a,b,c in T:
        u=[b[k]-a[k] for k in range(3)];w=[c[k]-a[k] for k in range(3)]
        if (u[1]*w[2]-u[2]*w[1],u[2]*w[0]-u[0]*w[2],u[0]*w[1]-u[1]*w[0])==(0,0,0): deg+=1
    return len(bad),bad[:2],deg,round(v/6/100/100/400/1000,1)
for n,cl,ball in [(8,False,8),(8,True,8),(6,False,8),(10,False,6),(5,False,8),(7,False,8),(9,True,6),(12,False,5),(6,False,14)]:
    t=time.time(); b=bc.Box(n,ball,closed=cl)
    mv={(i,(i*3+k*2+1)%n) for i in range(b.nu) for k in range(3)}; mv={m for m in mv if m[0]!=m[1]}
    P=bc.parts(b,mv)
    print(n,cl,ball,b.size(),'step',b.step,{k:(len(T),)+closed(T) for k,T in P.items()},round(time.time()-t,1))
for n in (6,7,8,9,10,12): print(n,bc.largest_ball(n),bc.largest_ball(n,closed=True))
