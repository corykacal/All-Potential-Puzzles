exec(open('/tmp/gear.py').read().split("if __name__")[0])
d=json.load(open('/tmp/gears.json')); m=gear_model(d,layers=('flange',))
for per in (8,32):
    f=m['freedoms'][2]; f['range']=[0,1]; f['cyclic']=False; f['cells']=per; m['places']={}
    r=run(m,mode=1,minarc=100,maxsec=1,side=float(sys.argv[1]),crowd=int(sys.argv[2])); print(per,r['cells'],r['rooms'],r['inner_rooms'],r['lps'],r['seconds'],len(r['components']))
