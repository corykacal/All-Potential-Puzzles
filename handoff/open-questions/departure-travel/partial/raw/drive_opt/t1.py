from torn import *
r=-12/17; U=np.array([[1,0],[1,r]]);U=U/nrm(U)[:,None]
w=np.array([1.,0]);la=np.array([-1.,1]);a=1-(1/r+2)+0  # h=(-17/12,1); h=la-(1-a)w
h=np.array([1/r,1]); om=la-h; e2=om  # e2=(1-alpha) w
P=.448*.3; w0=np.array([P,-P/r])
print(cell((la,w),e2),valid((la,w),e2),cost(U,w0,(la,w),e2), [list(map(list,b)) for b in BAS if set(map(tuple,map(tuple,b)))=={(-1,1),(1,0)}], nrm(np.array([-1.,1])),nrm(w))
