# lean-out threshold, 2D: pivot (own pin) at distance l and depth k below the floor; depth h; pitch 1; play g each side
import math
def rect(x0,z0,x1,z1): return [(x0,z0),(x1,z0),(x1,z1),(x0,z1)]
def sat(P,Q):
    for A in (P,Q):
        for i in range(4):
            (x1,z1),(x2,z2)=A[i],A[(i+1)%4]; nx,nz=z2-z1,x1-x2
            a=[nx*x+nz*z for x,z in P]; b=[nx*x+nz*z for x,z in Q]
            if max(a)<=min(b)+1e-12 or max(b)<=min(a)+1e-12: return False
    return True
def need(l,k,h,N=400):
    def ok(g):
        r=(1-g)/2
        fing=rect(-r,0,r,h+5)
        pil=[rect(-1-r,-.5,-1+r,h),rect(1-r,-.5,1+r,h),rect(-2,-k-.5,1.5,0)]
        I=(-g,g)
        for i in range(1,N+1):
            th=min(1.,2.5*h/l)*i/N; c,s=math.cos(th),math.sin(th)
            m=(1-r)-r*(c+s)   # shift left for the own square pin
            if m<0: return False
            good=[]
            M=40
            for j in range(-M,M+1):
                dx=m*j/M
                def T(p):
                    x,z=p[0]-l,p[1]+k
                    return (l+c*x-s*z+dx, -k+s*x+c*z-m)  # left side goes down
                if not any(sat([T(p) for p in P],fing) for P in pil): good.append(dx)
            if not good: return False
            # clear?
            top=max(T(p)[1] for p in pil[0]+pil[1])
            # T uses last dx; height does not depend on dx
            if top<=0: return True
            lo,hi=min(good),max(good)
            if hi<I[0] or lo>I[1]: return False
            I=(lo,hi)
        return False
    a,b=0,.5
    for _ in range(14):
        m=(a+b)/2
        if ok(m): b=m
        else: a=m
    return b
for h in (1,2):
  for k in (1,-h/2):
    print('h',h,'k',k,[(l,round(need(l,k,h),3)) for l in (6,8,10,14,20,40)])
