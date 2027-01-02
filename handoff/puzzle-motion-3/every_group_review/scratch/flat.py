# Four lengths p,q,r,s with the same answer: labels on the triangular lattice give a periodic flat plane in the
# triangle complex of <X,Y,Z | X^t Y^t Z^t = 1>. Compute two translations as words and print them for GAP.
from collections import deque
P=(0,1,3,8)
lab=lambda i,j:P[(i%2)+2*(j%2)]
# up triangle U(i,j): (i,j),(i+1,j),(i,j+1) label lab(i,j); down triangle D(i,j): (i+1,j),(i,j+1),(i+1,j+1) label lab(i+1,j+1)
col=lambda v:"ABC"[(v[0]-v[1])%3]
def verts(T):
    k,i,j=T
    return ((i,j),(i+1,j),(i,j+1)) if k=='U' else ((i+1,j),(i,j+1),(i+1,j+1))
def label(T):
    k,i,j=T
    return lab(i,j) if k=='U' else lab(i+1,j+1)
def nbrs(T):
    k,i,j=T
    return [('D',i,j),('D',i-1,j),('D',i,j-1)] if k=='U' else [('U',i,j),('U',i+1,j),('U',i,j+1)]
def step(T,S):
    """word w with S = (g w, label S) when T = (g, label T)"""
    e=set(verts(T))&set(verts(S)); c=''.join(sorted(col(v) for v in e)); t,s=label(T),label(S)
    assert len(e)==2 and t!=s
    return {'AB':[],'BC':[('y',t-s)],'AC':[('x',s-t)]}[c]
# check at every vertex: orientation of colours must be the same for all triangles of one kind
start=('U',0,0); word={start:[]}; Q=deque([start])
while Q:
    T=Q.popleft()
    for S in nbrs(T):
        if S not in word and max(abs(S[1]),abs(S[2]))<=7:
            word[S]=word[T]+step(T,S); Q.append(S)
def show(w): return '*'.join(f'{a}^{b}' for a,b in w)
# translations: even coordinates, (i-j) divisible by 3
vec=[(i,j) for i in range(-6,7) for j in range(-6,7) if i%2==0 and j%2==0 and (i-j)%3==0 and (i,j)!=(0,0)]
vec.sort(key=lambda v:v[0]**2+v[0]*v[1]+v[1]**2)
for v in vec[:6]: print(v,show(word[('U',)+v]))
open('flat_words.txt','w').write('\n'.join(show(word[('U',)+v]) for v in vec[:6]))
