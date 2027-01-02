exec(open('/tmp/ft2.py').read().split("t=time.time()")[0])
s=math.sqrt(200)
for e in (1e-5,1e-7,-1e-5,-1e-7):
    r=solve(rect_room(10,10,s+e,s+e),verbose=1); r.pop('path',None); print(e,r)
