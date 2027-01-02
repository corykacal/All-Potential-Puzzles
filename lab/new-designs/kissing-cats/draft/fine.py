import sys,time,pickle
from s2 import *
def fine(a,b,start8,N,F=48,goalset=None):
    R=build(a,b); C,U=tables(R,F); t=time.time()
    cnt,dist,h,far,E=bfs(C,U,[0],N,F); s=enc([x*N//8 for x in start8],N)
    return dict(N=N,cnt=cnt,deep=len(h)-1,fromstart=int(dist[s]),far=dec(far,N),t=round(time.time()-t,1))
if __name__=="__main__":
    best=pickle.load(open("best_1.pkl","rb"))
    for k in map(int,sys.argv[2:]):
        b=best[k]; print(k,b[0],b[1],b[2:4]); print("  ",fine(b[2],b[3],b[5],16)); print("  ",fine(b[2],b[3],b[5],24))
