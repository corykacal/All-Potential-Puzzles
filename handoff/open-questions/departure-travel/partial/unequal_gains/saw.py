# Descent started from the brick state, which beats the linear rules. Needs lev2.py. Exploratory, floating point.
from lev2 import *
# sawtooth state constant along u2, closing jump at one level
for M,r in ((8,1),(16,1),(32,1),(64,1)):
    N1=12*M*r; sh=17*r; dirs=setupM(N1,M,sh); m2=.2239; mu=np.array([1-m2,m2]); L=linear(N1,M,sh)@mu
    l2=dirs[1][2];c2=dirs[1][3]
    for z in (.5,.7,.8):
      # level j=0..M-1, going j -> j-1 with x-> x+sh. s at level 0: dev sawtooth
      i=np.arange(N1); p=np.zeros((N1,M))
      # transport from level 0 down: level -k: p(x+k sh,-k)=p(x,0)-k*c2
      base=lambda x: -cw*z*((x%N1)/N1)
      for k in range(M): p[:, (-k)%M]=base(i-k*sh)-k*c2
      E0=energy(p,dirs,mu)[0]
      q,E=opt(p,dirs,mu,1500)
      print(M,z,'start',round(mu@E0,4),np.round(E0,3),'opt',round(mu@E,4),np.round(E,3),'lin',round(L.min(),4),flush=True)
