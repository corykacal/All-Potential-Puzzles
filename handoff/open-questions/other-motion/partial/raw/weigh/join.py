import re
h=open('head.txt').read()
def strip(f):
    s=open(f).read()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    ax=re.findall(r'^#print axioms .*$',s,flags=re.M)
    s=re.sub(r'^#print axioms .*\n?','',s,flags=re.M)
    s=s.strip()
    s=s.replace("namespace WeighPour\n","",1)
    s=s[:s.rindex("end WeighPour")].strip()
    return s,ax
import sys
out=[];axs=[]
for f in sys.argv[1:]:
    s,a=strip(f); 
    if f!='A.lean': s=re.sub(r'^open Motion Scale\n','',s,count=1,flags=re.M).strip()
    out.append(s); axs+=a
t=h+"namespace WeighPour\n"+"\n\n".join(out)+"\n\nend WeighPour\n\n"+"\n".join(axs)+"\n"
open('WeighPour.lean','w').write(t)
print([ (i+1,len(l)) for i,l in enumerate(t.split('\n')) if len(l)>100], t.count('sorry'))
