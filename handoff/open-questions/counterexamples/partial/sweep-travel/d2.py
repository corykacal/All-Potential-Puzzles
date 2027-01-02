from drive import consts
import numpy as np
for m in(3,5):
    D,A,H,B,K,J,lam=consts(m)
    g=lambda s:np.sqrt(1+J*J*(s+lam)**2)
    Q=lambda a:min(1,((g(max(0,1-a))+g(-max(0,1-a)))/2-A)/(B-A))
    L=lambda z:A/K*np.sqrt(1-max(0,1-K*z)**2)
    print(m,min((Q(j/64)+sum(L(Q(i/64)-Q(j/64)) for i in range(1,j))/64,j) for j in range(1,65) if Q(j/64)<1))
