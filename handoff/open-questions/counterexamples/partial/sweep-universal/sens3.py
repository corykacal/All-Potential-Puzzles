exec(open('sens.py').read().split("t=time.time()\n")[0])
for n in(8,10,12,14):
    sp=[(p,n-p) for p in range(5,n-2,2)]
    print(n,sp,'four with rows 2,n-1',works(world(sp,False),{('s',1),('s',n),('r',2),('r',n-1)}))
