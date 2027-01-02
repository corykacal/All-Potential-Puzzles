# Maze Iris. Second solver for the example ring. Run: python maze_iris_check.py
# independent re-check of a printed Maze Iris board (single-step moves, glides counted by 0-1 style BFS over (state) with maximal glides enumerated)
import sys, collections, itertools
def load(fn,R):
    L=open(fn).read().split('\n'); k=max(i for i,l in enumerate(L) if l.startswith('random')); rows=L[k+1:k+2*R]
    eth={};er={}
    for a in range(R):
        q=R-1-a; r=rows[2*a]; N=len(r.rstrip('\n'))//2 if a==0 else N
        for i in range(N): eth[i,q]=(r[2*i+1:2*i+2]=='-')
        if q:
            r=rows[2*a+1]
            for i in range(N): er[i,q-1]=(r[2*i:2*i+1]=='|')
    return N,eth,er,L[k]
def solve(N,R,J,eth,er,use):
    s0=(0,)+(0,)*J; D={s0:0}; q=collections.deque([s0]); best=None; G=0
    while q:
        s=q.popleft(); th=s[0]; r=s[1:]
        if all(r[j]==R-1 for j in use):
            G+=1
            if best is None: best=D[s]
        out=[]
        for d in (1,-1):
            t=th
            for _ in range(N-1):
                e=t if d>0 else (t-1)%N
                if not all(eth[(e+j*(N//J))%N,r[j]] for j in use): break
                t=(t+d)%N; out.append((t,)+r)
        for j in use:
            a=(th+j*(N//J))%N
            for d in (1,-1):
                x=r[j]
                while 0<=x+d<R and er[a,min(x,x+d)]: x+=d; out.append((th,)+r[:j]+(x,)+r[j+1:])
        for t in out:
            if t not in D: D[t]=D[s]+1; q.append(t)
    return best,len(D),G,max(D.values())
if __name__=="__main__":
  for fn,R in (('data/maze_iris_24.txt',4),):
    N,eth,er,h=load(fn,R); print(fn,'N',N,'|',h[:70]); print('   all',solve(N,R,3,eth,er,(0,1,2)),'pairs',[solve(N,R,3,eth,er,p)[0] for p in ((0,1),(0,2),(1,2))],'single',[solve(N,R,3,eth,er,(p,))[0] for p in range(3)])
