import json,sys
for f in sys.argv[1:]:
    j=json.load(open(f)); print(f.split('/')[-1],j['case'],len(j['rows']))
    for r in j['rows']: print(r['phi'],*[r.get(k) for k in('side','down','up','free')],r['at'].get('free'))
