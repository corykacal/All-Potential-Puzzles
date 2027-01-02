"""Play the board of proofs/FrictionHolds.lean cube by cube.

A hand moves a peg that only pushes. One loose plate lies in its way. For small puzzles with one-way
moves this walks through all arrangements that the peg reaches and compares them with the puzzle.
Run `python3 -B lab/push_plate.py`.
"""
import random
from collections import deque
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def build(N,mv):
    def F(x,y):
        if not(0<=x<5*N and 0<=y<4*N): return False
        i,j=x%5,y%4
        return i==1 or (i==2 and j<=1) or (i==3 and j>=1) or (i==4 and j==3) or (i==0 and j>=2)
    def bump(x,y):
        i,j,u,v=x%5,y%4,x//5,y//4
        return (i,j)==(0,3) or (i,j)==(3,2) or ((i,j)==(2,0) and (u,v) in mv) or ((i,j)==(0,0) and u==v)
    plate=set()
    for x in range(-2,5*N+2):
        for y in range(-1,4*N+1):
            plate.add((x,y,2))
            if bump(x,y): plate.add((x,y,1))
    hollow=set()
    for x in range(0,5*N):
        for y in range(4*N):
            if F(x,y): hollow.add((x,y,0))
    for x in range(-2,5*N+3):
        for y in range(-1,4*N+1):
            hollow.add((x,y,1)); hollow.add((x,y,2))
    return hollow,plate
add=lambda a,b:(a[0]+b[0],a[1]+b[1],a[2]+b[2])
def run(N,mv):
    hollow,plate=build(N,mv)
    def cells(p): return [p,(p[0],p[1],p[2]+1)]
    def steps(s):
        p,q=s
        for d in D:
            p2=add(p,d)
            P=cells(p2)
            hit=any((c[0]-q[0],c[1]-q[1],c[2]-q[2]) in plate for c in P)
            q2=add(q,d) if hit else q
            if not all(c in hollow for c in P): continue
            if hit and not all(add(c,q2) in hollow for c in plate): continue
            yield p2,q2
    look=lambda s: s[0][0]//5 if s[1][0]==0 else s[0][1]//4
    seen=set(); edges={}
    dq=deque([((5*u+1,4*u+1,0),(0,0,0)) for u in range(N)]); seen|=set(dq)
    got=set()
    while dq:
        s=dq.popleft(); edges[s]=[]
        for t in steps(s):
            edges[s].append(t)
            if look(t)!=look(s): got.add((look(s),look(t)))
            if t not in seen: seen.add(t); dq.append(t)
    # quiet reach from every state: all allowed targets in exactly one change
    assert got==set(mv),(got,mv)
    for s in seen:
        Q={s}; st=[s]; out=set()
        while st:
            a=st.pop()
            for t in edges[a]:
                if look(t)==look(s):
                    if t not in Q: Q.add(t); st.append(t)
                else: out.add(look(t))
        assert out=={v for (u,v) in mv if u==look(s)},(s,out)
    return len(seen)


def main():
    random.seed(1)
    for N in range(1,5):
        for _ in range(6):
            mv={(u,v) for u in range(N) for v in range(N) if u!=v and random.random()<.4}
            print(N,"positions",len(mv),"moves",run(N,mv),"arrangements reached")

if __name__=="__main__":
    main()
