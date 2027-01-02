import sys
from itertools import product
data=open('seen6.bin','rb').read(); k=32
seen=set()
for i in range(0,len(data),k): seen.add(data[i:i+k])
print(len(seen))
def name(t): return ''.join(str(r+1) for r in range(5) if t>>r&1)
# enumerate all
D=[];
for a in range(7):
    t=(a,6-a,15-a,a-1)
    if min(t)>=0: D.append(t)
low=[0b11,0b01,0b10,0]; # masks for ranks1,2
up=[0b11000,0b10000,0b01000,0]
def tab(x,y):
    res=[]
    def rec(i,rem,rows):
        if i==4:
            if not any(rem): res.append(tuple(rows))
            return
        for p in range(min(x[i],rem[0])+1):
            for q in range(min(x[i]-p,rem[1])+1):
                for r in range(min(x[i]-p-q,rem[2])+1):
                    s=x[i]-p-q-r
                    if s<=rem[3]: rec(i+1,(rem[0]-p,rem[1]-q,rem[2]-r,rem[3]-s),rows+[(p,q,r,s)])
    rec(0,y,[]); return res
allm=set()
for x in D:
    for y in D:
        for T in tab(x,y):
            c=bytearray(k)
            for i in range(4):
                for j in range(4): c[low[i]|up[j]|4]=T[i][j]
            allm.add(bytes(c))
print(len(allm), len(seen-allm))
for c in allm-seen: print({name(t):c[t] for t in range(k) if c[t]})
