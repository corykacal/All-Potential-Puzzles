import re,sys
parts=sys.argv[1:]
out=[open('header.txt').read().rstrip(),"","namespace ThickRope","open Motion","","variable {P V K : Type}",""]
ax=[]
for p in parts:
    s=open(p+'.lean').read()
    ax+=re.findall(r'^#print axioms .*$',s,re.M)
    s=re.sub(r'^(#print axioms .*|import .*|namespace ThickRope|open Motion|variable \{P V K : Type\}|end ThickRope)\n?','',s,flags=re.M)
    out.append(s.strip()+"\n")
out.append("end ThickRope\n")
seen=[]
[seen.append(a) for a in ax if a not in seen]
open('ThickRope.lean','w').write(re.sub(r'\n{3,}','\n\n',"\n".join(out))+"\n"+"\n".join(seen)+"\n")
