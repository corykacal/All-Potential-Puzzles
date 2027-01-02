import numpy as np
src=open('direct.py').read().split("seen=set()")[0]
exec(src)
tri=((np.array([0.,0]),np.array([1.,0])),(np.array([0.,2.8]),np.array([1.,0])),(np.array([2.8,0]),np.array([-1.,0])))
for s in range(4):
    rng=np.random.default_rng(s)
    m,x=solve(tri,20)
    np.set_printoptions(precision=3,suppress=True)
    print(m);print('t',x[:6].reshape(3,2).tolist());print('e',x[6:12].reshape(3,2).tolist());print('O',x[12:14],'g',x[14:17]);print('via',x[17:23].reshape(3,2).tolist())
