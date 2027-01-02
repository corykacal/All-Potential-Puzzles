exec(open('/home/user/swarm/many_hands/scratch/fam.py').read().split("for h,ks")[0].replace("def ok(x,y): return y==-1 or x==k or","def ok(x,y): return y==-1 or x==k+1 or").replace("<=p[i]<=k for","<=p[i]<=k+1 for"))
for h,ks in((2,(4,5,6,8,9,10,12,20,40)),(3,(8,12,15))):
    for k in ks: print(h,k,run(h,k),'claim',h*k,h*k,k+6*h-5,flush=True)
