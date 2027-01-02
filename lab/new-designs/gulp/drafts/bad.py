import sys; sys.path.insert(0,".."); from solve import *
b=Box(); f=("L11","s21","s42"); p=np.flatnonzero(b.fits(f,False)&~b.fits(f)); print(len(p))
i=[k for k in p if b.masks(k)["crown"]==b.masks(162448)["crown"]]; print(len(i))
for k in i[:6]: print(k); print(show(b.masks(k)))
