"""Turn .puz voxel puzzles (github.com/Linsanity81/High-LevelPuzzle) into parts files. Usage: puz2json.py file.puz order out.json shrink level"""
import sys, json, itertools, re
import numpy as np
def maximal(mask):
    n=mask.shape; S=np.zeros([k+1 for k in n],int); S[1:,1:,1:]=mask.cumsum(0).cumsum(1).cumsum(2)
    def full(a,b): 
        v=(S[b[0],b[1],b[2]]-S[a[0],b[1],b[2]]-S[b[0],a[1],b[2]]-S[b[0],b[1],a[2]]+S[a[0],a[1],b[2]]+S[a[0],b[1],a[2]]+S[b[0],a[1],a[2]]-S[a[0],a[1],a[2]])
        return v==(b[0]-a[0])*(b[1]-a[1])*(b[2]-a[2])
    out=[]
    for a in itertools.product(*[range(k) for k in n]):
        if not mask[a]: continue
        for b in itertools.product(*[range(a[i]+1,n[i]+1) for i in range(3)]):
            if not full(a,b): continue
            ok=True
            for i in range(3):
                if a[i]>0:
                    a2=list(a);a2[i]-=1
                    if full(a2,b): ok=False;break
                if b[i]<n[i]:
                    b2=list(b);b2[i]+=1
                    if full(a,b2): ok=False;break
            if ok: out.append((a,b))
    return out
def main(f,order,out,shrink,level):
    t=open(f).read().split(); n=[int(x) for x in t[:3]]; L=np.array([int(x) for x in t[6:6+n[0]*n[1]*n[2]]])
    A=L.reshape(n) if order=="0" else L.reshape(n[::-1]).transpose(2,1,0)
    U=10000; e=int(shrink); parts=[]
    for k in range(1,A.max()+1):
        b=[[U*x+e for x in a]+[U*x-e for x in c] for a,c in maximal(A==k)]
        parts.append({"name":"P%d"%k,**({"fixed":True} if k==1 else {}),"boxes":b})
    json.dump({"name":out.split("/")[-1][:-5],"unit":"um","cell":U,"shrink":e,"parts":parts,"start":{},"goal":{"out":"any"},
      "expect":{"grid_level":int(level),"solvable":True,"source":"Chen, Wang, Song, Bickel 2022, https://github.com/Linsanity81/High-LevelPuzzle ; level recomputed by ~/work/lit/level.cpp"}},open(out,"w"))
    return sum(len(p["boxes"]) for p in parts)
if __name__=="__main__": print(sys.argv[1].split("/")[-1],main(*sys.argv[1:]),"boxes")
