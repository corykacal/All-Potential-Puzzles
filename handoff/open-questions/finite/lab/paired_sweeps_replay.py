import sys,re
def run(text,n):
    word=[(t[0],)+tuple(map(int,t[1:].split(','))) for t in text.split()]
    G={tuple(sorted(w[1:])) for w in word if w[0]=='R' and len(w)==3}; H={tuple(sorted(w[1:])) for w in word if w[0]=='C' and len(w)==3}
    pose=[[(-1,2)]*n for _ in range(n)]
    for w in word:
        for a in w[1:]:
            for b in range(n):
                if w[0]=='R': x,y=pose[a][b]; pose[a][b]=(x,-y)
                else: x,y=pose[b][a]; pose[b][a]=(y,x)
    ok=all(pose[i][j]==((1,-2) if i==j else (-1,2)) for i in range(n) for j in range(n))
    from collections import Counter
    vr=Counter(a for w in word if w[0]=='R' for a in w[1:]); vc=Counter(a for w in word if w[0]=='C' for a in w[1:])
    return len(word),ok,sorted(G),sorted(H),dict(vr),dict(vc)
if __name__=="__main__":
    for l in sys.stdin:
        m=re.match(r'.*?n=(\d+) cost=(\d+) : (.*)',l)
        if m: print(run(m[3],int(m[1])))
