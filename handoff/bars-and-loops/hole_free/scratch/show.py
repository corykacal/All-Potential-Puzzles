import pickle
from glue import *
def draw(T):
    s=size(T)
    for f in ((0,1),(0,2),(1,2)):
        print(f,s[f[0]],'x',s[f[1]]);print('\n'.join(''.join('o' if (a,b) in T[f] else '#' for b in range(s[f[1]])) for a in range(s[f[0]])))
b=pickle.load(open('best0.pkl','rb'))
k=[t for t in b if t[0]==3 and len(t[1])==4 and t[2]==(2,)*6][0]
T=b[k][2];P=positions(T);print('K4',size(T),len(P),[len(K) for K in parts(P)]);draw(T)
K=max(parts(P),key=len);print(kind(K)[:2],len(core(K)))
th=pickle.load(open('thetas.pkl','rb'))
key=min(th,key=lambda q:th[q][0][0]*th[q][0][1]*th[q][0][2]);T=dict(key);P=positions(T);print('theta',size(T),len(P),[len(K) for K in parts(P)]);draw(T)
