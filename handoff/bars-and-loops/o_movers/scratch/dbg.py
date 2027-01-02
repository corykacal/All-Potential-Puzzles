import sys
sys.path.insert(0,'/home/user/swarm/o_movers/lab')
import test_one_body as t
for name in ('SPHERE','PLANE','HAT','S3','Q8','TORUS'):
    P=t.make(getattr(t,name)); n,w=t.relators(P); k,s=t.eliminate(n,w)
    print(name,n,[len(x) for x in w],'->',k,s)
    try: print(t.group_order(k,s))
    except OverflowError: print('overflow')
print(t.group_order(1,[[1,1]]),t.group_order(2,[[1,1],[2,2,2],[1,2,1,2]]),t.group_order(2,[[1,1,-2,-2],[1,2,1,-2]]),t.group_order(1,[[1,1,-1]]))
