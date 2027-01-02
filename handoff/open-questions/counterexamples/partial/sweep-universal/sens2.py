exec(open('sens.py').read().split("t=time.time()\n")[0])
for sp in ([(3,3)],[(3,5),(5,3)],[(3,5)],[(5,3)],[(3,7),(5,5),(7,3)],[(3,9),(5,7),(7,5),(9,3)]):
    n=sum(sp[0]); m={('s',1),('s',n),('r',1,'+'),('r',n-2,'-')}
    print(n,sp,'directed',works(world(sp,True),m),'five',works(world(sp,False),{('s',1),('s',n),('r',1),('r',2),('r',n-1)}),flush=True)
for sp in ([(3,7)],[(5,5)],[(3,7),(5,5)],[(3,9),(5,7),(7,5)]):
    n=sum(sp[0]);print(sp,'four',works(world(sp,False),{('s',1),('s',n),('r',1),('r',n-2)}),flush=True)
