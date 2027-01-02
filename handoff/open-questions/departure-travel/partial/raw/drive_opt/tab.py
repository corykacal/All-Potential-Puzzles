from relax import *
for dd in ([(2,1),(9,7)],[(2,1),(4,3)],[(2,1),(5,4)],[(2,1),(1,1)],[(2,1),(13,10)],[(2,1),(22,17)],[(2,1),(31,24)],[(2001,1002),(31,24)],[(2001,1001),(31,24)],[(2001,1002),(1,1)],[(2.9098+2.90065,2.9098),(4.32,3.3459)]):
    dirs=setup(1,dd);R=linvals(1,dd and dirs);mu,val,act=game(1,dirs)
    print(dd,'mu',mu,'val',val,act)
    for k in [(0,0)]+[a for a,_ in act]: print('   ',k,np.round(R[k],4),[round(k[0]*d[0]+k[1]*d[1]+d[3],4) for d in dirs])
