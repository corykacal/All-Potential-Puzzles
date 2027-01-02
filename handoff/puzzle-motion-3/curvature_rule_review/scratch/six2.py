# weaker data on six switches: a loop made of a touching path, a path along K, a crossing path, a path along H
import sys, time
from six import close, bit, X, Y
def touch_bad(R,path): return any(R>>(t|X|Y)&1 for t in path)
t0=time.time()
def run(w1,w2,limit=10**7):
    """u=0 -w1-> A (y free), A -e-> A2 (x,y,xy free), A2 -w2-> u2 (x free), u2 -tau-> u (x,y free, not both)."""
    T=[0]; 
    for s in w1: T.append(T[-1]^1<<s)
    base=close(bit(T)|bit(v|Y for v in T)|1<<X|1<<(T[-1]|X)|1<<(T[-1]|X|Y))
    nodes=0; sols=[]; ends=0
    st=[(T[-1],(T[-1],),base)]
    while st:
        a,e,R=st.pop(); nodes+=1
        if touch_bad(R,(0,)): continue
        # finish along H
        S=[a]
        for s in w2: S.append(S[-1]^1<<s)
        R2=close(R|bit(S)|bit(v|X for v in S)|1<<(S[-1]|Y))
        if not touch_bad(R2,(0,S[-1])):
            ends+=1
            st2=[(S[-1],(S[-1],),R2)]
            while st2:
                v,path,Q=st2.pop(); nodes+=1
                if v==0: sols.append((e,path,Q)); continue
                for i in range(4):
                    w=v^1<<i
                    if w in path: continue
                    Q2=close(Q|1<<w|1<<(w|X)|1<<(w|Y))
                    if touch_bad(Q2,path+(w,0)): continue
                    st2.append((w,path+(w,),Q2))
        for i in range(4):
            b=a^1<<i
            if b in e: continue
            Rn=close(R|1<<b|1<<(b|X)|1<<(b|Y)|1<<(b|X|Y))
            st.append((b,e+(b,),Rn))
    return nodes,ends,len(sols),sols[:6]
if __name__=='__main__':
    for w2 in ((2,3),):
        r=run((0,1),w2); print(w2,r[:3]); 
        for s in r[3]: print(s[0],s[1],bin(s[2]).count('1'))
    print(time.time()-t0)
