import sys; sys.path.insert(0,"lab")
import crossbar_walls as W, json, subprocess
ms=json.loads(subprocess.run(["node","lab/crossbar_walls.js"],capture_output=True,text=True).stdout)
m=ms[1]; print(m["bar"],m["maze"],[W.give(m,16.7,step=h) for h in (1,.5,.25)],[W.give(m,16.7,step=h,rims=True) for h in (1,.5,.25)])
# straight tongue: three closed places from a held rim
def tongue(n,mm=5,held=True):
    lam=3.5
    half=mm/2*9-1  # hole is a square minus a strip
    a,b=-5.5,5.5; h=21.5
    shape=[[(-h,-h),(a,-h),(a,-h+lam+9*(n-1)+5.5),(b,-h+lam+9*(n-1)+5.5),(b,-h),(h,-h),(h,h),(-h,h)]]
    rule=[1]*25
    for v in range(n): rule[2*5+v]=0
    return W.give(dict(m=5,rule=rule,shape=shape),16.7,rims=held)
for n in (1,2,3,4):
    L=9*(n-1)+3.5; print(n,tongue(n),tongue(n,held=False),"beam",4*(L/11)**3+L*2*1.35*1.2/11)
