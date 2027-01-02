import json,sys
d=sys.argv[1]
m=lambda c:dict(color=c,roughness=.62)
parts={k:m(c) for k,c in dict(base="#394e61",wheel="#f6c21c",bar="#2f62dc",ring="#2f8f8a",arm="#5f7488",core="#8fa0ad",gem="#e5302a").items()}
json.dump(dict(dir=".",parts=parts,size=[1000,900],samples=16,shots=[dict(name="a",camera=dict(azimuth=60,elevation=28)),dict(name="b",camera=dict(azimuth=150,elevation=35)),dict(name="base",hide=["wheel","bar","ring","arm","core","gem"],camera=dict(azimuth=60,elevation=35)),dict(name="under",hide=["wheel","bar","ring","arm","core","gem"],camera=dict(azimuth=60,elevation=-35),ground=False)]),open(d+"/stl/scene.json","w"))
