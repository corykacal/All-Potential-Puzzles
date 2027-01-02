from geo import *
g=json.loads('{"re":14,"oe":10,"rm":30,"om":13,"w":3.6,"x":18,"y":14,"my":-16,"nr":0,"ny":12,"sym":0,"L":[[15,5.5],[120,10]],"R":[[180,5.5]],"bump":[[105,5],[15,7]],"tooth":[[150,6],[45,8]],"nose":[[285,12],[300,14]],"bite":[[15,7,4],[60,7,8]]}')
f=free_space(*parts(g)[:2],None); r=route(f,reg("sad"),reg("happy")); print(len(r)-1); show("r.png",g,r)
for b in(.1,.35,.5):
    f=free_space(*parts(g)[:2],None,buf=b); r=route(f,reg("sad"),reg("happy")); print(b,f.mean(),r and len(r)-1)
