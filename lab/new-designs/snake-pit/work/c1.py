import sys; sys.path.insert(0,'..'); from sketch_it import *
def foot2(p,**k):
    """outline of a snake seen from above, from its real parts"""
    m=snake(p,'red','red',**k)[0][0]; c=m.project(); return unary_union([Polygon(q) for q in c.to_polygons() if len(q)>3]).buffer(0)
def band(a,v,b,w=BW):
    L,_,_=curve((a,v,b)); k=ringof(a,v,b); m0=(V[a]+V[v])/2-CC[k]; m1=(V[b]+V[v])/2-CC[k]
    a0=math.atan2(m0[1],m0[0]); da=(math.atan2(m1[1],m1[0])-a0+math.pi)%(2*math.pi)-math.pi
    return LineString([CC[k]+R*np.array([math.cos(a0+da*s),math.sin(a0+da*s)]) for s in np.linspace(0,1,30)]).buffer(w/2,16,cap_style=2)
if __name__=="__main__":
    # snake from v0=4(tail) .. head, next spot n. v0 and n both on inner spots
    for p,n,ends in [((3,18,19,20,21),4,None),((21,4,3,2,1),0,None),((21,4,3,18,17),16,None),((15,2,3,4,5),8,None)]:
        v=p[0]; res=[]
        A0=[w for w in ADJ[v] if w!=p[1]]; A1=[w for w in ADJ[n] if w!=p[-1]]
        bt=band(A0[0],v,A0[-1]) if len(A0)>1 else None; bh=band(A1[0],n,A1[-1]) if len(A1)>1 else None
        row=[]
        for t in np.linspace(0,1,21):
            s=foot2(p,shift=t,ends=(A0[0],n)); row.append((round(float(t),2),None if bt is None else round(s.intersection(bt).area,1),None if bh is None else round(s.intersection(bh).area,1)))
        print(p,n); print(row)
