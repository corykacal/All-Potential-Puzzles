# enumerate NPC rules on n switches, find walls, inter-osculation
import sys, itertools, random
def npc(n,R):
    R=set(R)
    for v in R:
        nb=[i for i in range(n) if v^(1<<i) in R]
        for i,j,k in itertools.combinations(nb,3):
            a,b,c=1<<i,1<<j,1<<k
            if v^a^b in R and v^a^c in R and v^b^c in R and v^a^b^c not in R: return False
    return True
def walls(n,R):
    R=set(R); w={}; cnt=[0]*n
    for i in range(n):
        b=1<<i
        for v in R:
            if v&b or v^b not in R or (v,i) in w: continue
            c=cnt[i]; cnt[i]+=1
            st=[v]; w[(v,i)]=c
            while st:
                a=st.pop()
                for j in range(n):
                    if j==i: continue
                    u=a^(1<<j)
                    if u in R and u^b in R and (u,i) not in w: w[(u,i)]=c; st.append(u)
    return w,cnt
def interosc(n,R):
    R=set(R); w,cnt=walls(n,R)
    g=lambda v,i:(i,w[(v&~(1<<i),i)])
    cross=set(); osc=set()
    for v in R:
        nb=[i for i in range(n) if v^(1<<i) in R]
        for i,j in itertools.combinations(nb,2):
            p=(g(v,i),g(v,j))
            (cross if v^(1<<i)^(1<<j) in R else osc).add(p)
    return cross&osc,cnt
def euler(n,R):
    R=set(R); tot=0
    import functools
    # count cubes by dimension
    c=0
    for v in R:
        up=[i for i in range(n) if not v>>i&1 and v^(1<<i) in R]
        # cubes with bottom corner v
        def rec(k,cube,dirs):
            nonlocal c
            c+=(-1)**dirs
            for t in range(k,len(up)):
                b=1<<up[t]
                if all(x^b in R for x in cube): rec(t+1,cube+[x^b for x in cube],dirs+1)
        rec(0,[v],0)
    return c
def comps(n,R):
    R=set(R); s=set(); c=0
    for v in R:
        if v in s: continue
        c+=1; st=[v]; s.add(v)
        while st:
            a=st.pop()
            for i in range(n):
                b=a^(1<<i)
                if b in R and b not in s: s.add(b); st.append(b)
    return c
if __name__=='__main__':
    n=int(sys.argv[1]); N=1<<n
    if n<=4:
        # classes under symmetry
        seen=bytearray(1<<N) if n<=4 else None
        perms=[]
        for p in itertools.permutations(range(n)):
            for f in range(N):
                m=[0]*N
                for v in range(N):
                    u=0
                    for i in range(n):
                        if v>>i&1: u|=1<<p[i]
                    m[v]=u^f
                perms.append(m)
        cl=bad=0; tot=0
        for code in range(1<<N):
            if seen[code]: continue
            R=[v for v in range(N) if code>>v&1]
            for m in perms:
                c=0
                for v in R: c|=1<<m[v]
                seen[c]=1
            tot+=1
            if not npc(n,R): continue
            cl+=1
            io,cnt=interosc(n,R)
            if io:
                bad+=1
                if bad<=12: print(len(R),R,'walls',cnt,'chi',euler(n,R),'comps',comps(n,R),'io',io)
        print('classes',tot,'npc',cl,'inter-osculating',bad)
