"""Rewrite fields of entries in index/known.md.  usage: python3 -I apply.py KNOWN.md edits*.txt
edits format:  '### id  |class|' then '- field: text' lines (new value), '- field: DELETE' removes."""
import re,sys
known=sys.argv[1]; t=open(known,encoding='utf8').read()
order=['cite','says','read','gives','limits','use','for','where']
parts=re.split(r'(?m)^(?=### )',t)
idx={p.split('\n')[0][4:].strip():i for i,p in enumerate(parts) if p.startswith('### ')}
classes={}
for f in sys.argv[2:]:
    for b in re.split(r'(?m)^(?=### )',open(f,encoding='utf8').read())[1:]:
        L=b.rstrip('\n').split('\n'); m=re.match(r'### (\S+)\s*\|(.*?)\|',L[0]); id,c=m.group(1),m.group(2).strip()
        assert id not in classes,id
        classes[id]=c
        ed={}
        for l in L[1:]:
            if not l.strip(): continue
            k=re.match(r'- (\w+): (.*)$',l); assert k,l; ed[k.group(1)]=k.group(2).strip()
        p=parts[idx[id]]; lines=p.split('\n')
        body=[l for l in lines[1:] if l.startswith('- ')]; rest=p[p.rindex(body[-1])+len(body[-1]):]
        fl={re.match(r'- (\w+): ',l).group(1):l for l in body}; seq=[re.match(r'- (\w+): ',l).group(1) for l in body]
        for k,v in ed.items():
            if v=='DELETE': fl.pop(k,None); seq=[s for s in seq if s!=k]; continue
            if k not in seq:
                j=max([seq.index(s) for s in order[:order.index(k)] if s in seq],default=-1); seq.insert(j+1,k)
            fl[k]=f'- {k}: {v}'
        parts[idx[id]]=lines[0]+'\n'+'\n'.join(fl[s] for s in seq)+rest
open(known,'w',encoding='utf8').write(''.join(parts))
from collections import Counter
print(Counter(classes.values())); print(len(classes))
