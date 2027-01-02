# Turns one measured pool into stopper_sets.json and the ladder table. Run: python3 make_sets.py measured.jsonl POOLNUMBER out.json out.md "what was searched text file"
import json,sys,math
src,num,oj,om=sys.argv[1],int(sys.argv[2]),sys.argv[3],sys.argv[4]; note=open(sys.argv[5]).read() if len(sys.argv)>5 else ""
pools=[]
for l in open(src):
    d=json.loads(l)
    if 'pool' in d: pools.append([d,[]])
    else: pools[-1][1].append(d)
P,S=pools[num]; hole=[''.join('O' if P['hole']>>(x+3*y)&1 else '#' for x in range(3)) for y in range(3)]
cells=lambda t:[[int(c) for c in w] for w in t.split()]
def chiral(c):
    import itertools
    rots=[]
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1,-1),repeat=3):
            m=[[s[i] if p[i]==j else 0 for j in range(3)] for i in range(3)]
            det=sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))
            if det==1: rots.append(m)
    def can(q):
        best=None
        for m in rots:
            r=[tuple(sum(m[i][j]*v[j] for j in range(3)) for i in range(3)) for v in q]; lo=[min(v[i] for v in r) for i in range(3)]; r=sorted(tuple(v[i]-lo[i] for i in range(3)) for v in r)
            if best is None or r<best: best=r
        return best
    return can(c)!=can([[-x,y,z] for x,y,z in c])
def lying(c): # the way it prints: every cube on a cube or on the bed, widest foot first
    import itertools
    best=None
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1,-1),repeat=3):
            m=[[s[i] if p[i]==j else 0 for j in range(3)] for i in range(3)]
            det=sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))
            if det!=1: continue
            r=[[sum(m[i][j]*v[j] for j in range(3)) for i in range(3)] for v in c]; lo=[min(v[i] for v in r) for i in range(3)]; r=[[v[i]-lo[i] for i in range(3)] for v in r]; h={tuple(v) for v in r}
            if any(v[2] and (v[0],v[1],v[2]-1) not in h for v in r): continue
            k=(-sum(v[2]==0 for v in r),max(v[2] for v in r))
            if best is None or k<best[0]: best=(k,sorted(r))
    return best[1]
pool=[{"name":chr(65+i),"cubes":len(t.split()),"cells":lying(cells(t)),"hasMirrorTwin":chiral(cells(t))} for i,t in enumerate(P['pool'])]
good=[s for s in S if not s.get('bad') and s['turnOpens']==0 and s['turnUnknown']==0 and s['singleOk'] and s['steady'] and s['false']>=2 and s['slides']>0]
def level(s): return (math.log10(s['guidedSteps']) if s['guidedSteps']>0 else 5.2)+.12*s['slides']+.25*math.log10(s['false'])
good.sort(key=level)
out=[]
for i,s in enumerate(good):
    out.append({"step":i+1,"blocks":s['blocks'],"count":s['count'],"emptyCells":s['voids'],"finished":s['finished'],"slides":s['slides'],"paper":s['paper'],"falseBoxes":s['false'],"buildable":1,"blocksThatCouldPlug":s['couldPlug'],
      "partFilledReached":s['reach'],"deadEnds":s['deadEnds'],"cannotFinish":s['doomed'],"guidedChance":s['guidedChance'],"guidedSteps":None if s['guidedSteps']<0 else s['guidedSteps'],"blindChance":s['blindOdds'],"quarterTurnsOpenAnother":False,
      "slidesByTippingOnly":s['tipOnly'],"offCentrePushes":s['offCentre'],"weakestPush":s['weakestPush'],"frictionFlag":s['offCentre']>0,"difficulty":round(level(s),2),
      "solution":[{"block":m['block'],"way":m['way'],"cubes":m['cubes'],"push":None if m['push']==9 else ("tip" if m['push']<0 else m['push']),"to":[[int(v) for v in c.split(',')] for c in m['to'].split()]} for m in s['moves']]})
D={"box":{"inside":[3,3,3],"lid":"one cube thick","hole":hole,"holeMask":P['hole'],"holeMaskBits":"bit x+3y; x to the right, y to the back","cube_mm":16},"cells":"[x,y,z], z=0 on the floor, z=3 in the hole. finished: 36 letters, x first, then y, then z from the floor up, as in stopper.js",
   "pool":pool,"challenges":out}
json.dump(D,open(oj,'w'),separators=(',',':'))
t="| Step | Blocks | Fewest slides | False boxes | Dead ends | Guided player, steps | Tip only / off centre |\n|---|---|---|---|---|---|---|\n"
for c in out: t+=f"| {c['step']} | {' '.join(c['blocks'])} | {c['slides']} | {c['falseBoxes']} | {c['deadEnds']} | {'needs a second shift' if c['guidedSteps'] is None else format(round(c['guidedSteps']),',')} | {c['slidesByTippingOnly']} / {c['offCentrePushes']} |\n"
b="| Block | Cubes | Layers as it prints, floor first |\n|---|---|---|\n"
for p in pool:
    c=p['cells']; X=max(v[0] for v in c)+1; Y=max(v[1] for v in c)+1; Z=max(v[2] for v in c)+1
    b+=f"| {p['name']} | {p['cubes']} | "+"  then  ".join("`"+"/".join("".join('#' if [x,y,z] in c else '.' for x in range(X)) for y in range(Y))+"`" for z in range(Z))+f"{' (has a mirror twin, not in the pool)' if p['hasMirrorTwin'] else ''} |\n"
open(om,'w').write(note.replace("{TABLE}",t).replace("{POOL}",b).replace("{HOLE}"," / ".join(hole)).replace("{N}",str(len(out))))
print(len(S),"good sets measured,",len(good),"kept"); print(t)
