# T = E+N-1-h, h = most blocks on the way from the start to a room
import itertools,subprocess,sys,random
N=int(sys.argv[1]);maxE=int(sys.argv[2]);sample=int(sys.argv[3]);random.seed(2)
P=list(itertools.combinations(range(N),2))
def reach(x,es,ban=None):
    st=[x];seen={x}
    while st:
        v=st.pop()
        for a,b in es:
            for p,q in((a,b),(b,a)):
                if p==v and q!=ban and q not in seen: seen.add(q);st.append(q)
    return seen
def h(es):
    best=0
    for v in range(1,N): # cut rooms between 0 and v, plus one
        best=max(best,1+sum(v not in reach(0,es,c) for c in range(1,N) if c!=v))
    return best
n=bad=0;seen=set()
it=range(1,1<<len(P)) if not sample else (random.getrandbits(len(P)) for _ in range(sample))
for mask in it:
    es=tuple(P[i] for i in range(len(P)) if mask>>i&1)
    if len(es)>maxE or len(reach(0,es))<N or es in seen: continue
    seen.add(es)
    o=subprocess.run(['./w','edges:%d:'%N+','.join('%d-%d'%e for e in es),'task=learn'],capture_output=True,text=True).stdout
    n+=1
    if int(o.split('price=')[1].split()[0])!=len(es)+N-1-h(es): bad+=1;print(es,o,h(es))
print(N,n,'maps',bad,'bad')
