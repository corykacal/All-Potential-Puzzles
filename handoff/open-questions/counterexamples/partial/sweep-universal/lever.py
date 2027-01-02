from mpmath import mp, mpf, sqrt
mp.dps=40; e=mpf('0.05')
Hh=lambda t:mpf(0) if t<=0 else mpf(8) if t>=11 else 8*(3*(t/11)**2-2*(t/11)**3)
dH=lambda t:mpf(0) if t<=0 or t>=11 else 48*t*(11-t)/1331
def L(x):
    # direct minimisation over the disk by ternary search on many cells plus normal equation
    best=mpf(10**9);N=2000
    f=lambda a:Hh(x+a)-sqrt(max(mpf(0),e*e-a*a))
    i=min(range(N+1),key=lambda i:f(-e+2*e*i/N)); lo=-e+2*e*max(i-1,0)/N;hi=-e+2*e*min(i+1,N)/N
    for _ in range(150):
        a=lo+(hi-lo)/3;b=hi-(hi-lo)/3
        if f(a)<f(b):hi=b
        else:lo=a
    return f(lo)
J=lambda s,p,q:(p+q)/2-e*sqrt(1+((q-p)/s)**2)
def out(label,x,dummy=mpf(0)):
    v=[L(24-(x if i==label else mpf(0))) for i in range(1,8)]+[dummy]
    for s in(24,48,96): v=[J(s,a,b) for a,b in zip(v[::2],v[1::2])]
    return v[0]
x=mpf('17.019'); print('L',mp.nstr(L(mpf('6.981')),16),[mp.nstr(out(i,x),9) for i in range(1,8)],[mp.nstr(out(7,mpf(y)),9) for y in('17.020','17.021')])
print('matched',[mp.nstr(out(i,x,L(mpf(24))),12) for i in range(1,8)])
