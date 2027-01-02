import json
d=json.load(open('/tmp/gears.json')); print(d['layout']); print(len(d['rule']['arcs']), d['rule']['arcs'][0], d['rule']['solution'],len(d['rule']['starts']),len(d['rule']['reached']),d['rule']['L'],d['heights'])
for k,v in d['cuts'].items(): print(k,[(len(l),round(min(p[0] for p in l),2),round(max(p[0] for p in l),2)) for l in v])
