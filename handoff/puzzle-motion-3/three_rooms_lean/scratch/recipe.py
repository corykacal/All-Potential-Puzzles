# turn the recipe of the draft into short codes and replay it with an independent model of the small board
import re,collections
src=open('/home/user/swarm/planar_part/scratch/ThreeRooms_unfinished.lean').read()
body=src[src.index('def recipe'):src.index('theorem recipe_works')]
ops=[]
for m in re.finditer(r'\((\d+), \.(sq|add) ⟨(\d),(\d),(\d)⟩\)|\((\d+), \.cut\)',body):
    if m[6] is not None: ops.append((int(m[6]),'cut',None))
    else: ops.append((int(m[1]),m[2],(int(m[3]),int(m[4]),int(m[5]))))
def room(x,y): return (x,y) in ((1,1),(3,1),(1,3))
def area(a,x,y): return [y<=2,x<=2,x>=2 or y>=2][a]
def outline(a,x,y):
    return area(a,x,y) and [x in(0,4) or y in(0,2), x in(0,2) or y in(0,4), x in(0,4) or y in(0,4) or (x==2 and y<=2) or (y==2 and x<=2)][a]
def legal(p):
    x,y,h=p
    if not(0<=x<=4 and 0<=y<=4): return False
    return (not room(x,y)) if h==0 else outline(h//2,x,y) if h%2 else area(h//2-1,x,y)
def step(p,q):
    if p[2]==q[2]: return abs(p[0]-q[0])+abs(p[1]-q[1])==1
    a,b=sorted((p[2],q[2]))
    return p[:2]==q[:2] and ((a==0 and b in(1,3,5)) or (b==a+1 and a%2==1))
P=[(x,y,h) for h in range(7) for y in range(5) for x in range(5) if legal((x,y,h))]
print('poses',len(P),'steps',sum(step(p,q) for p in P for q in P)//2,'ops',len(ops),collections.Counter(o[1] for o in ops))
lap=[(1,2,0),(0,2,0),(0,1,0),(0,0,0),(1,0,0),(2,0,0),(2,1,0),(2,2,0)]
base=(2,2,0); play=lap+lap; mx=0
for i,k,f in ops:
    full=[base]+play
    if k=='sq':
        c,d,e=full[i:i+3]; assert legal(f) and step(c,f) and step(f,e); play[i]=f
    elif k=='cut':
        assert full[i]==full[i+2]; del play[i:i+2]
    else:
        assert legal(f) and step(full[i],f); play[i:i]=[f,full[i]]
    full=[base]+play; mx=max(mx,len(play))
    assert all(legal(p) for p in full) and all(step(a,b) for a,b in zip(full,full[1:]))
print('end',play,'longest',mx)
code=lambda p:100*p[2]+10*p[1]+p[0]
out=[]
for i,k,f in ops: out.append('(%d, %s)'%(i,{'sq':'.sq %s','add':'.add %s','cut':'.cut%s'}[k]%(f'{code(f)}' if f else '')))
open('recipe.txt','w').write(', '.join(out))
print(', '.join(out)[:300])
