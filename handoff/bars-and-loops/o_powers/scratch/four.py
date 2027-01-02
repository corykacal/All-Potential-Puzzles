import sys; sys.path.insert(0,'/home/user/swarm/o_powers/lab')
import two_quaternions as q
def proj(a,p):
    b=q.negate(a,p); return min(a,b)
def porder(a,p):
    n=1;b=a
    while proj(b,p)!=proj(q.ONE,p): b=q.mul(b,a,p); n+=1
    return n
best=[]
for p in (11,13,19,23,29,37,41,43):
    o={x:porder((0,p-1,1,x),p) for x in range(p) if (x*x-4)%p}
    done=False
    for x in o:
        for z in o:
            if x==z or o[x]%2==0 or o[z]%2==0 or done: continue
            a,b,c=q.controls(p,x,z)
            T=q.period(p,x,z) if True else 0
            if T%2==0: continue
            seen={}; u=v=w=q.ONE
            for t in range(T):
                seen.setdefault(proj(q.mul(q.mul(u,v,p),w,p),p),t)
                u=q.mul(u,a,p);v=q.mul(v,b,p);w=q.mul(w,c,p)
            inv=[g for g in seen if (g[0]+g[3])%p==0]
            for i,g in enumerate(inv):
                for h in inv[i+1:]:
                    k=q.mul(g,h,p)
                    if (k[0]+k[3])%p==0 and proj(k,p) in seen:
                        print(p,(x,z),'orders',o[x],o[z],'T',T,g,h,[seen[proj(m,p)] for m in (g,h,k)], 'slots',len(q.Plane(p).slots)); done=True;break
                if done:break
    if done and p>=19: break
