import sys,time; sys.argv=["x","--quick"]
src=open("/home/user/work/lantern/final/friction/friction.py").read().replace("sys.exit(main())","").replace("__file__","'/home/user/work/lantern/final/friction/friction.py'")
exec(src)
for b in range(3):
    P,N,S=leans(bar_contacts(b),[0,1,3,4,5]); print(b,len(S),sum(map(len,S))/len(S))
    for pl in ("pad middle","pad edge","tooth"):
        q=bar_pushes(pl,b,30); t=time.time(); n=0
        for s in S[:10]:
            for x in q[:5]: holds(P[list(s)],N[list(s)],.5,x[1],np.array(x[2])); n+=1
        print(pl,len(q),"ms",(time.time()-t)/n*1e3)
P,N,S=leans(floor_contacts(0),[0,1,2,3,4]); print("floor",len(S),sum(map(len,S))/len(S))
