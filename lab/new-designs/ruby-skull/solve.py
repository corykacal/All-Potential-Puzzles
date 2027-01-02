"""Ruby Skull: the rule, its depth, and a check of the rule against true outlines in the plane. About 1 minute."""
import sys, math, itertools
sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import explore, careless
a=52.0; R=60.9; r=8.0; rp=4.0                       # corner of the lanes, pin radius on the bone, ruby, pin
AL=45-math.degrees(math.acos(a/R))                  # a bone swings this far each way
N=dict(TL=(-a,a),tl=(-19,a),tr=(19,a),TR=(a,a),BL=(-a,-a),bl=(-19,-a),br=(19,-a),BR=(a,-a),L=(-a,0),R=(a,0),EL=(-19,84),ER=(19,84),
  oTL=(-78,a),oL=(-78,0),oBL=(-78,-a),oTR=(78,a),oR=(78,0),oBR=(78,-a))
LANES=[('TL','tl'),('tl','tr'),('tr','TR'),('TR','R'),('R','BR'),('BR','br'),('br','bl'),('bl','BL'),('BL','L'),('L','TL'),('tl','EL'),('tr','ER'),
  ('TL','oTL'),('L','oL'),('oL','oBL'),('oBL','BL'),('TR','oTR'),('R','oR'),('oR','oBR'),('oBR','BR')]
A={}
for u,v in LANES: A.setdefault(u,[]).append(v); A.setdefault(v,[]).append(u)
# Bone 0 lies from upper right to lower left, bone 1 from upper left to lower right. Each end shuts one of two lanes at its corner.
G={}
def end(side,corner,bone,shut): G[side,corner]=('push',bone,1-shut); G[corner,side]=('need',bone,1-shut)
end('tr','TR',0,0);end('R','TR',0,1);end('bl','BL',0,0);end('L','BL',0,1)
end('tl','TL',1,0);end('L','TL',1,1);end('br','BR',1,0);end('R','BR',1,1)
def moves(s,G=G):
    p,b=s
    for i in (0,1):
        u,w=p[i],p[1-i]
        for v in A[u]:
            if v==w: continue
            g=G.get((u,v)); nb=b
            if g and g[0]=='need' and b[g[1]]!=g[2]: continue
            if g and g[0]=='push': nb=tuple(g[2] if k==g[1] else b[k] for k in (0,1))
            yield (u,v),(tuple(sorted((v,w))),nb)
won=lambda s:s[0]==('EL','ER')
def trips(route):
    t=[]
    for u,v in route:
        if t and t[-1][-1]==u: t[-1].append(v)
        else: t.append([u,v])
    return t
START=(('bl','br'),(1,1))
def angle(k,b): return math.radians((45+(AL if b==0 else -AL)) if k==0 else (135-(AL if b==0 else -AL)))
def pins(th): return [(k,s*R*math.cos(th[k]),s*R*math.sin(th[k]),s) for k in (0,1) for s in (1,-1)]
LIM=[(math.radians(45-AL),math.radians(45+AL)),(math.radians(135-AL),math.radians(135+AL))]
def roll(u,v,other,th,stick=.18,step=.25):
    """Push one ruby down a lane with real outlines. A bone turns only if the push is not too square to its swing."""
    th=list(th);(x0,y0),(x1,y1)=N[u],N[v];n=int(math.hypot(x1-x0,y1-y0)/step)
    for i in range(1,n+1):
        x,y=x0+(x1-x0)*i/n,y0+(y1-y0)*i/n
        for k,px,py,s in pins(th):
            d=math.hypot(px-x,py-y)
            if d>=r+rp: continue
            nx,ny=(px-x)/d,(py-y)/d; t=(-py/R)*nx+(px/R)*ny
            if abs(t)<stick: return None
            for _ in range(4000):
                th[k]+=math.copysign(.0005,t); qx,qy=s*R*math.cos(th[k]),s*R*math.sin(th[k])
                if not LIM[k][0]-1e-3<=th[k]<=LIM[k][1]+1e-3: return None
                if math.hypot(qx-x,qy-y)>=r+rp: break
            for z in (1,-1):                          # either end may meet the waiting ruby
                if math.hypot(z*R*math.cos(th[k])-N[other][0],z*R*math.sin(th[k])-N[other][1])<r+rp-.01: return None
    return tuple(th)
if __name__=="__main__":
    r0=explore(START,moves,won); t=trips(r0['route'])
    print("bone swing each way %.1f degrees, bone end travels %.0f mm"%(AL,2*R*math.sin(math.radians(AL))))
    print({k:v for k,v in r0.items() if k[0]!='_' and k not in('route','hardest_start')})
    print("one shortest solution, %d trips:"%len(t),' | '.join('-'.join(q) for q in t))
    print("same length from every setting of the bones:",[explore((('bl','br'),b),moves,won)['shortest'] for b in itertools.product((0,1),repeat=2)])
    G1=lambda keep:{k:v for k,v in G.items() if v[1] in keep}
    for nm,keep in(("no bones",()),("first bone only",(0,)),("second bone only",(1,))): print(nm,explore(START,lambda s:moves(s,G1(keep)),won)['shortest'])
    far=r0['_far'];E=r0['_edges']; dead=[s for s in E if s not in far]
    print("dead positions by place:",sorted({s[0] for s in dead}))
    import random;rn=random.Random(3);c=0
    for _ in range(2000):
        s=START;l=None
        for _ in range(100):
            o=[q for _,q in moves(s)];o=[q for q in o if q!=l] or o;l,s=s,rn.choice(o)
            if won(s): c+=1;break
    print("random play wins within 100 moves: %.1f%%"%(c/20))
    c=[0]*60
    for s in far: c[far[s]]+=1
    print("starts by distance:",{d:n for d,n in enumerate(c) if n})
    # rule against outlines: every move and every refused move, from every reached position, bones as the last push left them
    ok=bad=0;seen=set();q=[(START[0],(angle(0,1),angle(1,1)),START[1])]
    while q and ok<60000:
        p,th,b=q.pop(); key=(p,tuple(round(x,2) for x in th))
        if key in seen: continue
        seen.add(key); leg=dict((m,s) for m,s in moves((p,b)))
        for i in (0,1):
            for v in A[p[i]]:
                if v==p[1-i]: continue
                out=roll(p[i],v,p[1-i],th)
                if (out is not None)==((p[i],v) in leg):
                    ok+=1
                    if out: s=leg[p[i],v]; q.append((s[0],out,s[1]))
                else: bad+=1; print("differs",p,b,(p[i],v),[round(math.degrees(x),1) for x in th],out) if bad<6 else None
    print("outline check: %d pushes agree with the rule, %d differ, %d positions"%(ok,bad,len(seen)))
