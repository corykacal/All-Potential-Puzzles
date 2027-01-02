import body as B; from body import *
s=read(['._GG_.','aaGGbb','___fcc','.ddf_.','..ee..']); x=explore(s,moves,goal); E=x["_edges"]
def setup(**k):
    for a,v in k.items(): setattr(B,a,v)
    B.OUT=unary_union([disc2(B.R),affinity.translate(disc2(B.r),0,B.HY)]).convex_hull; B.BELLY=region().buffer(.3,join_style=2)
    B.POSTS=[xy(x,y) for x in range(1,W) for y in range(1,H) if not {(x,y),(x-1,y),(x,y-1),(x-1,y-1)}&BAD]
    B.BLK={t:block(t) for t in "Ghv"}; B.FIX=cm([plate(),shell()]+[a for a,_ in decor()]); B.BC={t:cm([B.BLK[t]]) for t in B.BLK}
    gl=[weight(u) for u in E if goal(u)]; ng=[weight(u) for u in E if not goal(u)]
    lean=sorted(float(np.degrees(np.arctan2(abs(w[1]),-w[2]))) for w in gl)
    print(k,"mass %.0f G %.0f light %.1f fixed %.0f@%.1f | goal y %.1f..%.1f lean med %.0f max %.0f | lowest other %.1f"%(gl[0][0],B.BC['G'][0],B.BC['h'][0],B.FIX[0],B.FIX[2],min(w[2] for w in gl),max(w[2] for w in gl),lean[len(lean)//2],lean[-1],min(w[2] for w in ng)),flush=True)
setup(D=34.,LH=22.); setup(D=32.,LH=18.); setup(D=34.,LH=22.,GTOP=46.,R=72.,SEAT=.8,HY=84.)
