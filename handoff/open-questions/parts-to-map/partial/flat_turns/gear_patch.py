s=open('/tmp/gear.py').read()
s=s.replace("    xs=[p[0] for p in cuts['Tray flange'][0]+","""    pts=sorted(tuple(p) for l in cuts['Tray flange'] for p in l); hull=[]
    for seq in (pts,pts[::-1]):
        h=[]
        for p in seq:
            while len(h)>1 and (h[-1][0]-h[-2][0])*(p[1]-h[-2][1])-(h[-1][1]-h[-2][1])*(p[0]-h[-2][0])<=1e-9: h.pop()
            h.append(p)
        hull+=h[:-1]
    if not doors:
        for z in range(len(layers)): fixed+=[dict(layer=z,poly=p) for p in outside(thin(hull,2.5)[0],60)]
    xs=[p[0] for p in cuts['Tray flange'][0]+""")
s=s.replace("m=gear_model(d);","m=gear_model(d,layers=tuple(sys.argv[2].split(',')),per=int(sys.argv[3]));")
open('/tmp/gear.py','w').write(s)
