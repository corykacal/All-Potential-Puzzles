import math,time
def board(H):
    d=(H+1)//2; S=set()
    for y in range(d): S|={(2*i,y) for i in range(y)}|{(x,y) for x in range(2*y,2*y+4)}
    S|={(x,d) for x in range(2*d+3)}
    if H%2==0: S|={(0,-1),(1,-1)}
    return sorted(S),(2*d+2,d)
def run(H,k,lim):
    C,G=board(H); ix={c:i for i,c in enumerate(C)}; mv=[]
    for dx,dy in((1,0),(-1,0),(0,1),(0,-1)):
        m=[]
        for c in C:
            x,y=c
            while (x+dx,y+dy) in ix: x+=dx;y+=dy
            m.append(ix[x,y])
        mv.append(m)
    K=k+1; n=len(C); cur={bytes(K if c==G else 0 for c in C):1}; win=bytes([K])*n
    L=0
    while win not in cur:
        L+=1; nx={}
        for f,c in cur.items():
            g=bytes(min(K,a+1) for a in f)
            for m in mv:
                h=bytes(min(f[m[i]],g[i]) for i in range(n)); nx[h]=nx.get(h,0)+c
        cur=nx
        if len(cur)>lim: return None
    return L,cur[win]
def cat(j): return math.comb(2*j,j)//(j+1)
def form(H,k):
    K=k+1;m=H-1;l=m//2
    L=min(3*K,H+2*k)
    if H>k+3:c=cat(K)
    elif H==k+3:c=cat(K)+math.comb(m,l)-((H,k)==(3,0))
    else:c=math.comb(m,l)
    return L,c
t=time.time()
for H,k in [(h,k) for h in range(3,9) for k in range(4)]+[(3,6),(4,6),(3,7),(9,3),(9,4),(10,3),(11,2),(12,3)]:
    r=run(H,k,60000)
    print(H,k,r,form(H,k),'' if r is None or r==form(H,k) else 'MISMATCH',flush=True)
    if time.time()-t>200:break
