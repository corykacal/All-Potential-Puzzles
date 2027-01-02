import sys
from math import gcd
from comp import places,multis,turn,moves
def go(N1,c1,N2,c2,p,b,m,raises=(0,1,2)):
    A,B=places(N1,c1,N2,c2); n=N1+N2-2
    IA=[x for x in A if x not in B]; IB=[x for x in B if x not in A]
    def w(s): return sum(s[x]=='b' for x in IA)+sum(s[x]=='m' for x in IB)
    def conj(s):
        # E=alpha beta alpha^-1 etc with a plain at X ; each composite is legal step by step
        out=[]
        if s[0]!='.': return out
        for P,Q in ((A,B),(B,A)):
            for k in (1,):
                x=turn(s,P,1)
                for d in (1,-1):
                    bl='m' if Q is B else 'b'
                    # Q turn by d legal
                    chk = x[0] if d==1 else x[Q[1]]
                    if chk==bl: continue
                    y=turn(x,Q,d)
                    # P back: needs piece at P[1] not blocked
                    bp='b' if P is A else 'm'
                    if y[P[1]]==bp: continue
                    out.append(turn(y,P,-1))
        # T = F^-1 then E : compose
        return out
    S=list(multis(p,b,m)); W={s:w(s) for s in S}
    adj={s:[] for s in S}
    for s in S:
        nb=[y for _,y in moves(s,A,B)]; e=conj(s); nb+=e
        for x in e: nb+=conj(x)
        for y in set(nb): adj[s].append(y)
    res=[]
    for r in raises:
        good=set();
        # level process: s good if can reach lower good W via path staying <= W[s]+r
        lv=sorted(set(W.values()))
        bad=0
        good=set(s for s in S if W[s]==0)
        for L in lv[1:]:
            # within states W<=L+r, which reach good
            seen=set(good); st=list(good)
            while st:
                y=st.pop()
                for x in adj[y]:
                    if x not in seen and W[x]<=L+r: seen.add(x);st.append(x)
            bad+=sum(1 for s in S if W[s]==L and s not in seen)
            good|=set(s for s in seen if W[s]<=L)
        # count linking of W=0
        res.append(bad)
    return len(S),res
if __name__=='__main__':
    lo,hi,p=map(int,sys.argv[1:4])
    for N1 in range(3,hi):
      for N2 in range(3,N1+1):
        n=N1+N2-2
        if not lo<=n<=hi or N1-N2>1: continue
        for c1 in range(1,N1):
          for c2 in range(1,N2):
            ex=(c1==1 and gcd(c2,N2)>1) or (c2==1 and gcd(c1,N1)>1) or (2*c2==N2 and 2*c1<=N1) or (2*c1==N1 and 2*c2<=N2)
            if ex: continue
            bm=(N2-1,N1-2) if p==1 else (N1-2,N2-2)
            if N1==N2 and c2<c1: continue
            print(N1,c1,N2,c2,'pbm',p,*bm,go(N1,c1,N2,c2,p,*bm),flush=True)
