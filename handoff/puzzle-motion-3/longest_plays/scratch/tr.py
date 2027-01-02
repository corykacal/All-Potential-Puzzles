import sys,subprocess
sys.path.insert(0,'/home/user/swarm/longest_plays/scratch')
from collections import deque
def track(bad,s,t,k=4):
    n=len(s); legal=lambda p: all((i,j,p[i],p[j]) not in bad for j in range(n) for i in range(j))
    back={s:None}; q=deque([s])
    while q:
        p=q.popleft()
        for i in range(n):
            for a in (p[i]-1,p[i]+1):
                r=p[:i]+(a,)+p[i+1:]
                if 0<=a<k and r not in back and legal(r): back[r]=p; q.append(r)
    out=[]; p=t
    while p is not None: out.append(p); p=back[p]
    return out[::-1]
def run(T):
    n=len(T[0]); inp=f"{n} {len(T)}\n"+"\n".join(" ".join(map(str,p)) for p in T)
    return subprocess.run(['/home/user/swarm/longest_plays/scratch/lab'],input=inp,capture_output=True,text=True).stdout.strip()
if __name__=="__main__":
    from four import family
    for n in (1,2,3,4):
        bad,s,t=family(n); print(run(track(bad,s,t)))
    # the best plays of three bars
    seen=set()
    for line in open('/home/user/swarm/longest_plays/scratch/all34.txt'):
        T=[tuple(map(int,w)) for w in line.split(':')[1].split()]
        r=run(T); key=r.split('alternations ')[1].split(':')[0]+' / '+r.split('both ends B: ')[1].split(':')[0]
        if key not in seen: seen.add(key); print(r)
