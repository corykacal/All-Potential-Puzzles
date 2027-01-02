# six switches: p q r s = bits 0..3, x = bit 4, y = bit 5.  Path tau in the base 4-cube on which H and K touch.
import sys, itertools, time
N=64; X=16; Y=32
cubes=[]
for d in itertools.combinations(range(6),3):
    rest=[i for i in range(6) if i not in d]
    for f in range(8):
        b=sum((f>>k&1)<<rest[k] for k in range(3))
        cubes.append([b|sum((g>>k&1)<<d[k] for k in range(3)) for g in range(8)])
masks=[sum(1<<v for v in c) for c in cubes]
def close(R):
    ch=True
    while ch:
        ch=False
        for m in masks:
            t=R&m
            if t!=m and bin(t).count('1')==7: R|=m; ch=True
    return R
def bit(vs): 
    r=0
    for v in vs: r|=1<<v
    return r
def grid(order_w,order_v):
    P=[0,1<<order_w[0],3]; Q=[0,1<<order_v[0],12]
    return P,Q
def run(second):
    count=0; best=None
    P=[0,1,3]; Q=[0,4,12]      # u=0000, A=u+p+q (crossing), u'=1111 ; C=0011 second crossing
    board=[a|b for a in P for b in Q]
    S=[3|b for b in Q]         # from A to u'
    T=[a for a in P]           # from u to A
    M=bit(board)|bit(v|X for v in S)|bit(v|Y for v in T)|1<<(3|X|Y)
    if second:
        S2=[b for b in Q]; T2=[a|12 for a in P]
        M|=bit(v|X for v in S2)|bit(v|Y for v in T2)|1<<(12|X|Y)
    M|=bit([0|X,0|Y,15|X,15|Y])
    M=close(M)
    bad=(1<<(0|X|Y))|(1<<(15|X|Y))
    sols=[]; nodes=0
    if M&bad: return 'immediate contradiction',0
    st=[(15,(15,),M)]
    while st:
        v,path,R=st.pop(); nodes+=1
        if v==0: sols.append((path,R)); continue
        for i in range(4):
            w=v^1<<i
            if w in path: continue
            R2=close(R|1<<w|1<<(w|X)|1<<(w|Y))
            if any(R2>>(t|X|Y)&1 for t in path+(w,)): continue
            st.append((w,path+(w,),R2))
    return nodes,len(sols),sols[:5]
t=time.time()
print('both crossings',run(True)); print('one crossing',run(False)); print(time.time()-t)
